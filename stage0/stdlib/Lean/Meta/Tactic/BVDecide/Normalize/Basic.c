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
lean_object* l_Lean_Meta_Sym_DSimp_DSimpM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
double lean_float_of_nat(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Meta_Grind_closeGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_assignFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Sym_Simp_SimpM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_getLevel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
double lean_float_div(double, double);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_io_mono_nanos_now();
lean_object* lean_io_get_num_heartbeats();
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_hash___override___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps___lam__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0;
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__1_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Running pass: "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__13;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__5___boxed(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__1;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___boxed(lean_object**);
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Fixpoint iteration solved the goal"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__1_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__2;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withDoneResult___redArg___lam__0(lean_object* v_toPure_1_, lean_object* v_x_2_){
_start:
{
if (lean_obj_tag(v_x_2_) == 0)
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
switch(lean_obj_tag(v_t_44_))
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
default: 
{
lean_object* v_goal_51_; lean_object* v___x_52_; 
v_goal_51_ = lean_ctor_get(v_t_44_, 0);
lean_inc_ref(v_goal_51_);
lean_dec_ref_known(v_t_44_, 1);
v___x_52_ = lean_apply_1(v_k_45_, v_goal_51_);
return v___x_52_;
}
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
if (lean_obj_tag(v_x_96_) == 2)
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
if (lean_obj_tag(v_t_147_) == 0)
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
if (lean_obj_tag(v_x_179_) == 0)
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
if (lean_obj_tag(v_x_185_) == 0)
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
if (lean_obj_tag(v_mode_190_) == 0)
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
if (lean_obj_tag(v_keepCaches_218_) == 0)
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
else
{
lean_object* v_val_225_; uint8_t v___x_226_; 
v_val_225_ = lean_ctor_get(v_keepCaches_218_, 0);
v___x_226_ = lean_unbox(v_val_225_);
v___y_220_ = v___x_226_;
goto v___jp_219_;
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(lean_object* v_hyp_412_, lean_object* v_result_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_){
_start:
{
if (lean_obj_tag(v_result_413_) == 0)
{
lean_object* v___x_420_; 
lean_dec_ref_known(v_result_413_, 0);
v___x_420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_420_, 0, v_hyp_412_);
return v___x_420_;
}
else
{
lean_object* v_e_x27_421_; lean_object* v_proof_422_; lean_object* v_name_423_; lean_object* v_type_424_; lean_object* v_value_425_; lean_object* v_source_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_455_; 
v_e_x27_421_ = lean_ctor_get(v_result_413_, 0);
lean_inc_ref(v_e_x27_421_);
v_proof_422_ = lean_ctor_get(v_result_413_, 1);
lean_inc_ref(v_proof_422_);
lean_dec_ref_known(v_result_413_, 2);
v_name_423_ = lean_ctor_get(v_hyp_412_, 0);
v_type_424_ = lean_ctor_get(v_hyp_412_, 1);
v_value_425_ = lean_ctor_get(v_hyp_412_, 2);
v_source_426_ = lean_ctor_get(v_hyp_412_, 3);
v_isSharedCheck_455_ = !lean_is_exclusive(v_hyp_412_);
if (v_isSharedCheck_455_ == 0)
{
v___x_428_ = v_hyp_412_;
v_isShared_429_ = v_isSharedCheck_455_;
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
v_isShared_429_ = v_isSharedCheck_455_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___x_430_; 
lean_inc_ref(v_type_424_);
v___x_430_ = l_Lean_Meta_Sym_getLevel___redArg(v_type_424_, v_a_414_, v_a_415_, v_a_416_, v_a_417_, v_a_418_);
if (lean_obj_tag(v___x_430_) == 0)
{
lean_object* v_a_431_; lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_446_; 
v_a_431_ = lean_ctor_get(v___x_430_, 0);
v_isSharedCheck_446_ = !lean_is_exclusive(v___x_430_);
if (v_isSharedCheck_446_ == 0)
{
v___x_433_ = v___x_430_;
v_isShared_434_ = v_isSharedCheck_446_;
goto v_resetjp_432_;
}
else
{
lean_inc(v_a_431_);
lean_dec(v___x_430_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_446_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_441_; 
v___x_435_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___closed__2));
v___x_436_ = lean_box(0);
v___x_437_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_437_, 0, v_a_431_);
lean_ctor_set(v___x_437_, 1, v___x_436_);
v___x_438_ = l_Lean_mkConst(v___x_435_, v___x_437_);
lean_inc_ref(v_e_x27_421_);
v___x_439_ = l_Lean_mkApp4(v___x_438_, v_type_424_, v_e_x27_421_, v_proof_422_, v_value_425_);
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 2, v___x_439_);
lean_ctor_set(v___x_428_, 1, v_e_x27_421_);
v___x_441_ = v___x_428_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_445_; 
v_reuseFailAlloc_445_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_445_, 0, v_name_423_);
lean_ctor_set(v_reuseFailAlloc_445_, 1, v_e_x27_421_);
lean_ctor_set(v_reuseFailAlloc_445_, 2, v___x_439_);
lean_ctor_set(v_reuseFailAlloc_445_, 3, v_source_426_);
v___x_441_ = v_reuseFailAlloc_445_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
lean_object* v___x_443_; 
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 0, v___x_441_);
v___x_443_ = v___x_433_;
goto v_reusejp_442_;
}
else
{
lean_object* v_reuseFailAlloc_444_; 
v_reuseFailAlloc_444_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_444_, 0, v___x_441_);
v___x_443_ = v_reuseFailAlloc_444_;
goto v_reusejp_442_;
}
v_reusejp_442_:
{
return v___x_443_;
}
}
}
}
else
{
lean_object* v_a_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_454_; 
lean_del_object(v___x_428_);
lean_dec(v_source_426_);
lean_dec_ref(v_value_425_);
lean_dec_ref(v_type_424_);
lean_dec(v_name_423_);
lean_dec_ref(v_proof_422_);
lean_dec_ref(v_e_x27_421_);
v_a_447_ = lean_ctor_get(v___x_430_, 0);
v_isSharedCheck_454_ = !lean_is_exclusive(v___x_430_);
if (v_isSharedCheck_454_ == 0)
{
v___x_449_ = v___x_430_;
v_isShared_450_ = v_isSharedCheck_454_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_a_447_);
lean_dec(v___x_430_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_454_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
lean_object* v___x_452_; 
if (v_isShared_450_ == 0)
{
v___x_452_ = v___x_449_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v_a_447_);
v___x_452_ = v_reuseFailAlloc_453_;
goto v_reusejp_451_;
}
v_reusejp_451_:
{
return v___x_452_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg___boxed(lean_object* v_hyp_456_, lean_object* v_result_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_){
_start:
{
lean_object* v_res_464_; 
v_res_464_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v_hyp_456_, v_result_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_, v_a_462_);
lean_dec(v_a_462_);
lean_dec_ref(v_a_461_);
lean_dec(v_a_460_);
lean_dec_ref(v_a_459_);
lean_dec(v_a_458_);
return v_res_464_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult(lean_object* v_hyp_465_, lean_object* v_result_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_){
_start:
{
lean_object* v___x_474_; 
v___x_474_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v_hyp_465_, v_result_466_, v_a_468_, v_a_469_, v_a_470_, v_a_471_, v_a_472_);
return v___x_474_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___boxed(lean_object* v_hyp_475_, lean_object* v_result_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_){
_start:
{
lean_object* v_res_484_; 
v_res_484_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult(v_hyp_475_, v_result_476_, v_a_477_, v_a_478_, v_a_479_, v_a_480_, v_a_481_, v_a_482_);
lean_dec(v_a_482_);
lean_dec_ref(v_a_481_);
lean_dec(v_a_480_);
lean_dec_ref(v_a_479_);
lean_dec(v_a_478_);
lean_dec_ref(v_a_477_);
return v_res_484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___redArg(lean_object* v_hyp_485_, lean_object* v_result_486_){
_start:
{
lean_object* v_name_488_; lean_object* v_type_489_; lean_object* v_value_490_; lean_object* v_source_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_500_; 
v_name_488_ = lean_ctor_get(v_hyp_485_, 0);
v_type_489_ = lean_ctor_get(v_hyp_485_, 1);
v_value_490_ = lean_ctor_get(v_hyp_485_, 2);
v_source_491_ = lean_ctor_get(v_hyp_485_, 3);
v_isSharedCheck_500_ = !lean_is_exclusive(v_hyp_485_);
if (v_isSharedCheck_500_ == 0)
{
v___x_493_ = v_hyp_485_;
v_isShared_494_ = v_isSharedCheck_500_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_source_491_);
lean_inc(v_value_490_);
lean_inc(v_type_489_);
lean_inc(v_name_488_);
lean_dec(v_hyp_485_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_500_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v___x_495_; lean_object* v___x_497_; 
v___x_495_ = l_Lean_Meta_Sym_DSimp_Result_getResultExpr(v_type_489_, v_result_486_);
lean_dec_ref(v_type_489_);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 1, v___x_495_);
v___x_497_ = v___x_493_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_499_; 
v_reuseFailAlloc_499_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_499_, 0, v_name_488_);
lean_ctor_set(v_reuseFailAlloc_499_, 1, v___x_495_);
lean_ctor_set(v_reuseFailAlloc_499_, 2, v_value_490_);
lean_ctor_set(v_reuseFailAlloc_499_, 3, v_source_491_);
v___x_497_ = v_reuseFailAlloc_499_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
lean_object* v___x_498_; 
v___x_498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_498_, 0, v___x_497_);
return v___x_498_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___redArg___boxed(lean_object* v_hyp_501_, lean_object* v_result_502_, lean_object* v_a_503_){
_start:
{
lean_object* v_res_504_; 
v_res_504_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___redArg(v_hyp_501_, v_result_502_);
lean_dec_ref(v_result_502_);
return v_res_504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult(lean_object* v_hyp_505_, lean_object* v_result_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_, lean_object* v_a_512_){
_start:
{
lean_object* v___x_514_; 
v___x_514_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___redArg(v_hyp_505_, v_result_506_);
return v___x_514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___boxed(lean_object* v_hyp_515_, lean_object* v_result_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_){
_start:
{
lean_object* v_res_524_; 
v_res_524_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult(v_hyp_515_, v_result_516_, v_a_517_, v_a_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_);
lean_dec(v_a_522_);
lean_dec_ref(v_a_521_);
lean_dec(v_a_520_);
lean_dec_ref(v_a_519_);
lean_dec(v_a_518_);
lean_dec_ref(v_a_517_);
lean_dec_ref(v_result_516_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig___redArg(lean_object* v_a_525_){
_start:
{
lean_object* v_config_527_; lean_object* v___x_528_; 
v_config_527_ = lean_ctor_get(v_a_525_, 0);
lean_inc_ref(v_config_527_);
v___x_528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_528_, 0, v_config_527_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig___redArg___boxed(lean_object* v_a_529_, lean_object* v_a_530_){
_start:
{
lean_object* v_res_531_; 
v_res_531_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig___redArg(v_a_529_);
lean_dec_ref(v_a_529_);
return v_res_531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig(lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_){
_start:
{
lean_object* v_config_544_; lean_object* v___x_545_; 
v_config_544_ = lean_ctor_get(v_a_532_, 0);
lean_inc_ref(v_config_544_);
v___x_545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_545_, 0, v_config_544_);
return v___x_545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig___boxed(lean_object* v_a_546_, lean_object* v_a_547_, lean_object* v_a_548_, lean_object* v_a_549_, lean_object* v_a_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_){
_start:
{
lean_object* v_res_558_; 
v_res_558_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getConfig(v_a_546_, v_a_547_, v_a_548_, v_a_549_, v_a_550_, v_a_551_, v_a_552_, v_a_553_, v_a_554_, v_a_555_, v_a_556_);
lean_dec(v_a_556_);
lean_dec_ref(v_a_555_);
lean_dec(v_a_554_);
lean_dec_ref(v_a_553_);
lean_dec(v_a_552_);
lean_dec_ref(v_a_551_);
lean_dec(v_a_550_);
lean_dec_ref(v_a_549_);
lean_dec(v_a_548_);
lean_dec(v_a_547_);
lean_dec_ref(v_a_546_);
return v_res_558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes___redArg(lean_object* v_a_559_){
_start:
{
lean_object* v_mode_561_; lean_object* v___x_562_; lean_object* v___x_563_; 
v_mode_561_ = lean_ctor_get(v_a_559_, 1);
v___x_562_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_restrictedTypes(v_mode_561_);
v___x_563_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_563_, 0, v___x_562_);
return v___x_563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes___redArg___boxed(lean_object* v_a_564_, lean_object* v_a_565_){
_start:
{
lean_object* v_res_566_; 
v_res_566_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes___redArg(v_a_564_);
lean_dec_ref(v_a_564_);
return v_res_566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes(lean_object* v_a_567_, lean_object* v_a_568_, lean_object* v_a_569_, lean_object* v_a_570_, lean_object* v_a_571_, lean_object* v_a_572_, lean_object* v_a_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_){
_start:
{
lean_object* v_mode_579_; lean_object* v___x_580_; lean_object* v___x_581_; 
v_mode_579_ = lean_ctor_get(v_a_567_, 1);
v___x_580_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_restrictedTypes(v_mode_579_);
v___x_581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_581_, 0, v___x_580_);
return v___x_581_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes___boxed(lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_, lean_object* v_a_587_, lean_object* v_a_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_, lean_object* v_a_593_){
_start:
{
lean_object* v_res_594_; 
v_res_594_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getRestrictedTypes(v_a_582_, v_a_583_, v_a_584_, v_a_585_, v_a_586_, v_a_587_, v_a_588_, v_a_589_, v_a_590_, v_a_591_, v_a_592_);
lean_dec(v_a_592_);
lean_dec_ref(v_a_591_);
lean_dec(v_a_590_);
lean_dec_ref(v_a_589_);
lean_dec(v_a_588_);
lean_dec_ref(v_a_587_);
lean_dec(v_a_586_);
lean_dec_ref(v_a_585_);
lean_dec(v_a_584_);
lean_dec(v_a_583_);
lean_dec_ref(v_a_582_);
return v_res_594_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode___redArg(lean_object* v_a_595_){
_start:
{
lean_object* v_mode_597_; uint8_t v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; 
v_mode_597_ = lean_ctor_get(v_a_595_, 1);
v___x_598_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_isPush(v_mode_597_);
v___x_599_ = lean_box(v___x_598_);
v___x_600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_600_, 0, v___x_599_);
return v___x_600_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode___redArg___boxed(lean_object* v_a_601_, lean_object* v_a_602_){
_start:
{
lean_object* v_res_603_; 
v_res_603_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode___redArg(v_a_601_);
lean_dec_ref(v_a_601_);
return v_res_603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode(lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_, lean_object* v_a_607_, lean_object* v_a_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_, lean_object* v_a_614_){
_start:
{
lean_object* v_mode_616_; uint8_t v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; 
v_mode_616_ = lean_ctor_get(v_a_604_, 1);
v___x_617_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_isPush(v_mode_616_);
v___x_618_ = lean_box(v___x_617_);
v___x_619_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_619_, 0, v___x_618_);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode___boxed(lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_, lean_object* v_a_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_isPushMode(v_a_620_, v_a_621_, v_a_622_, v_a_623_, v_a_624_, v_a_625_, v_a_626_, v_a_627_, v_a_628_, v_a_629_, v_a_630_);
lean_dec(v_a_630_);
lean_dec_ref(v_a_629_);
lean_dec(v_a_628_);
lean_dec_ref(v_a_627_);
lean_dec(v_a_626_);
lean_dec_ref(v_a_625_);
lean_dec(v_a_624_);
lean_dec_ref(v_a_623_);
lean_dec(v_a_622_);
lean_dec(v_a_621_);
lean_dec_ref(v_a_620_);
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget___redArg(lean_object* v_a_633_){
_start:
{
lean_object* v___x_635_; lean_object* v_target_636_; lean_object* v___x_637_; 
v___x_635_ = lean_st_ref_get(v_a_633_);
v_target_636_ = lean_ctor_get(v___x_635_, 2);
lean_inc_ref(v_target_636_);
lean_dec(v___x_635_);
v___x_637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_637_, 0, v_target_636_);
return v___x_637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget___redArg___boxed(lean_object* v_a_638_, lean_object* v_a_639_){
_start:
{
lean_object* v_res_640_; 
v_res_640_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget___redArg(v_a_638_);
lean_dec(v_a_638_);
return v_res_640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget(lean_object* v_a_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_){
_start:
{
lean_object* v___x_653_; lean_object* v_target_654_; lean_object* v___x_655_; 
v___x_653_ = lean_st_ref_get(v_a_642_);
v_target_654_ = lean_ctor_get(v___x_653_, 2);
lean_inc_ref(v_target_654_);
lean_dec(v___x_653_);
v___x_655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_655_, 0, v_target_654_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget___boxed(lean_object* v_a_656_, lean_object* v_a_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_){
_start:
{
lean_object* v_res_668_; 
v_res_668_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTarget(v_a_656_, v_a_657_, v_a_658_, v_a_659_, v_a_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_, v_a_666_);
lean_dec(v_a_666_);
lean_dec_ref(v_a_665_);
lean_dec(v_a_664_);
lean_dec_ref(v_a_663_);
lean_dec(v_a_662_);
lean_dec_ref(v_a_661_);
lean_dec(v_a_660_);
lean_dec_ref(v_a_659_);
lean_dec(v_a_658_);
lean_dec(v_a_657_);
lean_dec_ref(v_a_656_);
return v_res_668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId___redArg(lean_object* v_a_669_){
_start:
{
lean_object* v___x_671_; lean_object* v_target_672_; lean_object* v___x_673_; lean_object* v___x_674_; 
v___x_671_ = lean_st_ref_get(v_a_669_);
v_target_672_ = lean_ctor_get(v___x_671_, 2);
lean_inc_ref(v_target_672_);
lean_dec(v___x_671_);
v___x_673_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(v_target_672_);
lean_dec_ref(v_target_672_);
v___x_674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_674_, 0, v___x_673_);
return v___x_674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId___redArg___boxed(lean_object* v_a_675_, lean_object* v_a_676_){
_start:
{
lean_object* v_res_677_; 
v_res_677_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId___redArg(v_a_675_);
lean_dec(v_a_675_);
return v_res_677_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId(lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_){
_start:
{
lean_object* v___x_690_; lean_object* v_target_691_; lean_object* v___x_692_; lean_object* v___x_693_; 
v___x_690_ = lean_st_ref_get(v_a_679_);
v_target_691_ = lean_ctor_get(v___x_690_, 2);
lean_inc_ref(v_target_691_);
lean_dec(v___x_690_);
v___x_692_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(v_target_691_);
lean_dec_ref(v_target_691_);
v___x_693_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_693_, 0, v___x_692_);
return v___x_693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId___boxed(lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_, lean_object* v_a_705_){
_start:
{
lean_object* v_res_706_; 
v_res_706_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTargetMVarId(v_a_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_, v_a_699_, v_a_700_, v_a_701_, v_a_702_, v_a_703_, v_a_704_);
lean_dec(v_a_704_);
lean_dec_ref(v_a_703_);
lean_dec(v_a_702_);
lean_dec_ref(v_a_701_);
lean_dec(v_a_700_);
lean_dec_ref(v_a_699_);
lean_dec(v_a_698_);
lean_dec_ref(v_a_697_);
lean_dec(v_a_696_);
lean_dec(v_a_695_);
lean_dec_ref(v_a_694_);
return v_res_706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget___redArg(lean_object* v_target_707_, lean_object* v_a_708_){
_start:
{
lean_object* v___x_710_; lean_object* v_caches_711_; lean_object* v_typeAnalysis_712_; lean_object* v_hypotheses_713_; uint8_t v_didChange_714_; lean_object* v_eprBvProblem_715_; lean_object* v___x_717_; uint8_t v_isShared_718_; uint8_t v_isSharedCheck_725_; 
v___x_710_ = lean_st_ref_take(v_a_708_);
v_caches_711_ = lean_ctor_get(v___x_710_, 0);
v_typeAnalysis_712_ = lean_ctor_get(v___x_710_, 1);
v_hypotheses_713_ = lean_ctor_get(v___x_710_, 3);
v_didChange_714_ = lean_ctor_get_uint8(v___x_710_, sizeof(void*)*5);
v_eprBvProblem_715_ = lean_ctor_get(v___x_710_, 4);
v_isSharedCheck_725_ = !lean_is_exclusive(v___x_710_);
if (v_isSharedCheck_725_ == 0)
{
lean_object* v_unused_726_; 
v_unused_726_ = lean_ctor_get(v___x_710_, 2);
lean_dec(v_unused_726_);
v___x_717_ = v___x_710_;
v_isShared_718_ = v_isSharedCheck_725_;
goto v_resetjp_716_;
}
else
{
lean_inc(v_eprBvProblem_715_);
lean_inc(v_hypotheses_713_);
lean_inc(v_typeAnalysis_712_);
lean_inc(v_caches_711_);
lean_dec(v___x_710_);
v___x_717_ = lean_box(0);
v_isShared_718_ = v_isSharedCheck_725_;
goto v_resetjp_716_;
}
v_resetjp_716_:
{
lean_object* v___x_719_; lean_object* v___x_721_; 
v___x_719_ = lean_box(0);
if (v_isShared_718_ == 0)
{
lean_ctor_set(v___x_717_, 2, v_target_707_);
v___x_721_ = v___x_717_;
goto v_reusejp_720_;
}
else
{
lean_object* v_reuseFailAlloc_724_; 
v_reuseFailAlloc_724_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_724_, 0, v_caches_711_);
lean_ctor_set(v_reuseFailAlloc_724_, 1, v_typeAnalysis_712_);
lean_ctor_set(v_reuseFailAlloc_724_, 2, v_target_707_);
lean_ctor_set(v_reuseFailAlloc_724_, 3, v_hypotheses_713_);
lean_ctor_set(v_reuseFailAlloc_724_, 4, v_eprBvProblem_715_);
lean_ctor_set_uint8(v_reuseFailAlloc_724_, sizeof(void*)*5, v_didChange_714_);
v___x_721_ = v_reuseFailAlloc_724_;
goto v_reusejp_720_;
}
v_reusejp_720_:
{
lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_722_ = lean_st_ref_put(v_a_708_, v___x_721_);
v___x_723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_723_, 0, v___x_719_);
return v___x_723_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget___redArg___boxed(lean_object* v_target_727_, lean_object* v_a_728_, lean_object* v_a_729_){
_start:
{
lean_object* v_res_730_; 
v_res_730_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget___redArg(v_target_727_, v_a_728_);
lean_dec(v_a_728_);
return v_res_730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget(lean_object* v_target_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_, lean_object* v_a_738_, lean_object* v_a_739_, lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_){
_start:
{
lean_object* v___x_744_; lean_object* v_caches_745_; lean_object* v_typeAnalysis_746_; lean_object* v_hypotheses_747_; uint8_t v_didChange_748_; lean_object* v_eprBvProblem_749_; lean_object* v___x_751_; uint8_t v_isShared_752_; uint8_t v_isSharedCheck_759_; 
v___x_744_ = lean_st_ref_take(v_a_733_);
v_caches_745_ = lean_ctor_get(v___x_744_, 0);
v_typeAnalysis_746_ = lean_ctor_get(v___x_744_, 1);
v_hypotheses_747_ = lean_ctor_get(v___x_744_, 3);
v_didChange_748_ = lean_ctor_get_uint8(v___x_744_, sizeof(void*)*5);
v_eprBvProblem_749_ = lean_ctor_get(v___x_744_, 4);
v_isSharedCheck_759_ = !lean_is_exclusive(v___x_744_);
if (v_isSharedCheck_759_ == 0)
{
lean_object* v_unused_760_; 
v_unused_760_ = lean_ctor_get(v___x_744_, 2);
lean_dec(v_unused_760_);
v___x_751_ = v___x_744_;
v_isShared_752_ = v_isSharedCheck_759_;
goto v_resetjp_750_;
}
else
{
lean_inc(v_eprBvProblem_749_);
lean_inc(v_hypotheses_747_);
lean_inc(v_typeAnalysis_746_);
lean_inc(v_caches_745_);
lean_dec(v___x_744_);
v___x_751_ = lean_box(0);
v_isShared_752_ = v_isSharedCheck_759_;
goto v_resetjp_750_;
}
v_resetjp_750_:
{
lean_object* v___x_753_; lean_object* v___x_755_; 
v___x_753_ = lean_box(0);
if (v_isShared_752_ == 0)
{
lean_ctor_set(v___x_751_, 2, v_target_731_);
v___x_755_ = v___x_751_;
goto v_reusejp_754_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v_caches_745_);
lean_ctor_set(v_reuseFailAlloc_758_, 1, v_typeAnalysis_746_);
lean_ctor_set(v_reuseFailAlloc_758_, 2, v_target_731_);
lean_ctor_set(v_reuseFailAlloc_758_, 3, v_hypotheses_747_);
lean_ctor_set(v_reuseFailAlloc_758_, 4, v_eprBvProblem_749_);
lean_ctor_set_uint8(v_reuseFailAlloc_758_, sizeof(void*)*5, v_didChange_748_);
v___x_755_ = v_reuseFailAlloc_758_;
goto v_reusejp_754_;
}
v_reusejp_754_:
{
lean_object* v___x_756_; lean_object* v___x_757_; 
v___x_756_ = lean_st_ref_put(v_a_733_, v___x_755_);
v___x_757_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_757_, 0, v___x_753_);
return v___x_757_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget___boxed(lean_object* v_target_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_){
_start:
{
lean_object* v_res_774_; 
v_res_774_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setTarget(v_target_761_, v_a_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_);
lean_dec(v_a_772_);
lean_dec_ref(v_a_771_);
lean_dec(v_a_770_);
lean_dec_ref(v_a_769_);
lean_dec(v_a_768_);
lean_dec_ref(v_a_767_);
lean_dec(v_a_766_);
lean_dec_ref(v_a_765_);
lean_dec(v_a_764_);
lean_dec(v_a_763_);
lean_dec_ref(v_a_762_);
return v_res_774_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__0(void){
_start:
{
lean_object* v___x_775_; 
v___x_775_ = l_instMonadControlReaderT___redArg();
return v___x_775_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__1(void){
_start:
{
lean_object* v___x_776_; 
v___x_776_ = l_instMonadControlStateRefT_x27___redArg();
return v___x_776_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__2(void){
_start:
{
lean_object* v___x_777_; 
v___x_777_ = l_instMonadEIO___redArg();
return v___x_777_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3(void){
_start:
{
lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_778_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__2);
v___x_779_ = l_StateRefT_x27_instMonad___redArg(v___x_778_);
return v___x_779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg(lean_object* v_x_784_, lean_object* v_a_785_, lean_object* v_a_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_){
_start:
{
lean_object* v___x_796_; lean_object* v_target_797_; 
v___x_796_ = lean_st_ref_get(v_a_785_);
v_target_797_ = lean_ctor_get(v___x_796_, 2);
lean_inc_ref(v_target_797_);
lean_dec(v___x_796_);
if (lean_obj_tag(v_target_797_) == 2)
{
lean_object* v_goal_798_; lean_object* v___x_800_; uint8_t v_isShared_801_; uint8_t v_isSharedCheck_927_; 
v_goal_798_ = lean_ctor_get(v_target_797_, 0);
v_isSharedCheck_927_ = !lean_is_exclusive(v_target_797_);
if (v_isSharedCheck_927_ == 0)
{
v___x_800_ = v_target_797_;
v_isShared_801_ = v_isSharedCheck_927_;
goto v_resetjp_799_;
}
else
{
lean_inc(v_goal_798_);
lean_dec(v_target_797_);
v___x_800_ = lean_box(0);
v_isShared_801_ = v_isSharedCheck_927_;
goto v_resetjp_799_;
}
v_resetjp_799_:
{
lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v_toApplicative_805_; lean_object* v_toFunctor_806_; lean_object* v_toSeq_807_; lean_object* v_toSeqLeft_808_; lean_object* v_toSeqRight_809_; lean_object* v___f_810_; lean_object* v___f_811_; lean_object* v___f_812_; lean_object* v___f_813_; lean_object* v___x_814_; lean_object* v___f_815_; lean_object* v___f_816_; lean_object* v___f_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___f_823_; lean_object* v___f_824_; lean_object* v___x_825_; lean_object* v___f_826_; lean_object* v___f_827_; lean_object* v___x_828_; lean_object* v___f_829_; lean_object* v___f_830_; lean_object* v___x_831_; lean_object* v___f_832_; lean_object* v___f_833_; lean_object* v___x_834_; lean_object* v___f_835_; lean_object* v___f_836_; lean_object* v___x_837_; lean_object* v_toApplicative_838_; lean_object* v_toFunctor_839_; lean_object* v_toSeq_840_; lean_object* v_toSeqLeft_841_; lean_object* v_toSeqRight_842_; lean_object* v___f_843_; lean_object* v___f_844_; lean_object* v___x_845_; lean_object* v___f_846_; lean_object* v___f_847_; lean_object* v___f_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v_toApplicative_852_; lean_object* v___x_854_; uint8_t v_isShared_855_; uint8_t v_isSharedCheck_925_; 
v___x_802_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__0);
v___x_803_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__1);
v___x_804_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3);
v_toApplicative_805_ = lean_ctor_get(v___x_804_, 0);
v_toFunctor_806_ = lean_ctor_get(v_toApplicative_805_, 0);
v_toSeq_807_ = lean_ctor_get(v_toApplicative_805_, 2);
v_toSeqLeft_808_ = lean_ctor_get(v_toApplicative_805_, 3);
v_toSeqRight_809_ = lean_ctor_get(v_toApplicative_805_, 4);
v___f_810_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__4));
v___f_811_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__5));
lean_inc_ref_n(v_toFunctor_806_, 2);
v___f_812_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_812_, 0, v_toFunctor_806_);
v___f_813_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_813_, 0, v_toFunctor_806_);
v___x_814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_814_, 0, v___f_812_);
lean_ctor_set(v___x_814_, 1, v___f_813_);
lean_inc(v_toSeqRight_809_);
v___f_815_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_815_, 0, v_toSeqRight_809_);
lean_inc(v_toSeqLeft_808_);
v___f_816_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_816_, 0, v_toSeqLeft_808_);
lean_inc(v_toSeq_807_);
v___f_817_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_817_, 0, v_toSeq_807_);
v___x_818_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_818_, 0, v___x_814_);
lean_ctor_set(v___x_818_, 1, v___f_810_);
lean_ctor_set(v___x_818_, 2, v___f_817_);
lean_ctor_set(v___x_818_, 3, v___f_816_);
lean_ctor_set(v___x_818_, 4, v___f_815_);
v___x_819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_819_, 0, v___x_818_);
lean_ctor_set(v___x_819_, 1, v___f_811_);
v___x_820_ = l_StateRefT_x27_instMonad___redArg(v___x_819_);
v___x_821_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 3);
lean_closure_set(v___x_821_, 0, lean_box(0));
lean_closure_set(v___x_821_, 1, lean_box(0));
lean_closure_set(v___x_821_, 2, v___x_820_);
v___x_822_ = l_instMonadControlTOfPure___redArg(v___x_821_);
lean_inc_ref(v___x_822_);
v___f_823_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_823_, 0, v___x_803_);
lean_closure_set(v___f_823_, 1, v___x_822_);
v___f_824_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_824_, 0, v___x_803_);
lean_closure_set(v___f_824_, 1, v___x_822_);
v___x_825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_825_, 0, v___f_823_);
lean_ctor_set(v___x_825_, 1, v___f_824_);
lean_inc_ref(v___x_825_);
v___f_826_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_826_, 0, v___x_802_);
lean_closure_set(v___f_826_, 1, v___x_825_);
v___f_827_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_827_, 0, v___x_802_);
lean_closure_set(v___f_827_, 1, v___x_825_);
v___x_828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_828_, 0, v___f_826_);
lean_ctor_set(v___x_828_, 1, v___f_827_);
lean_inc_ref(v___x_828_);
v___f_829_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_829_, 0, v___x_803_);
lean_closure_set(v___f_829_, 1, v___x_828_);
v___f_830_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_830_, 0, v___x_803_);
lean_closure_set(v___f_830_, 1, v___x_828_);
v___x_831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_831_, 0, v___f_829_);
lean_ctor_set(v___x_831_, 1, v___f_830_);
lean_inc_ref(v___x_831_);
v___f_832_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_832_, 0, v___x_802_);
lean_closure_set(v___f_832_, 1, v___x_831_);
v___f_833_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_833_, 0, v___x_802_);
lean_closure_set(v___f_833_, 1, v___x_831_);
v___x_834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_834_, 0, v___f_832_);
lean_ctor_set(v___x_834_, 1, v___f_833_);
lean_inc_ref(v___x_834_);
v___f_835_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_835_, 0, v___x_802_);
lean_closure_set(v___f_835_, 1, v___x_834_);
v___f_836_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_836_, 0, v___x_802_);
lean_closure_set(v___f_836_, 1, v___x_834_);
v___x_837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_837_, 0, v___f_835_);
lean_ctor_set(v___x_837_, 1, v___f_836_);
v_toApplicative_838_ = lean_ctor_get(v___x_804_, 0);
v_toFunctor_839_ = lean_ctor_get(v_toApplicative_838_, 0);
v_toSeq_840_ = lean_ctor_get(v_toApplicative_838_, 2);
v_toSeqLeft_841_ = lean_ctor_get(v_toApplicative_838_, 3);
v_toSeqRight_842_ = lean_ctor_get(v_toApplicative_838_, 4);
lean_inc_ref_n(v_toFunctor_839_, 2);
v___f_843_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_843_, 0, v_toFunctor_839_);
v___f_844_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_844_, 0, v_toFunctor_839_);
v___x_845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_845_, 0, v___f_843_);
lean_ctor_set(v___x_845_, 1, v___f_844_);
lean_inc(v_toSeqRight_842_);
v___f_846_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_846_, 0, v_toSeqRight_842_);
lean_inc(v_toSeqLeft_841_);
v___f_847_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_847_, 0, v_toSeqLeft_841_);
lean_inc(v_toSeq_840_);
v___f_848_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_848_, 0, v_toSeq_840_);
v___x_849_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_849_, 0, v___x_845_);
lean_ctor_set(v___x_849_, 1, v___f_810_);
lean_ctor_set(v___x_849_, 2, v___f_848_);
lean_ctor_set(v___x_849_, 3, v___f_847_);
lean_ctor_set(v___x_849_, 4, v___f_846_);
v___x_850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_850_, 0, v___x_849_);
lean_ctor_set(v___x_850_, 1, v___f_811_);
v___x_851_ = l_StateRefT_x27_instMonad___redArg(v___x_850_);
v_toApplicative_852_ = lean_ctor_get(v___x_851_, 0);
v_isSharedCheck_925_ = !lean_is_exclusive(v___x_851_);
if (v_isSharedCheck_925_ == 0)
{
lean_object* v_unused_926_; 
v_unused_926_ = lean_ctor_get(v___x_851_, 1);
lean_dec(v_unused_926_);
v___x_854_ = v___x_851_;
v_isShared_855_ = v_isSharedCheck_925_;
goto v_resetjp_853_;
}
else
{
lean_inc(v_toApplicative_852_);
lean_dec(v___x_851_);
v___x_854_ = lean_box(0);
v_isShared_855_ = v_isSharedCheck_925_;
goto v_resetjp_853_;
}
v_resetjp_853_:
{
lean_object* v_toFunctor_856_; lean_object* v_toSeq_857_; lean_object* v_toSeqLeft_858_; lean_object* v_toSeqRight_859_; lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_923_; 
v_toFunctor_856_ = lean_ctor_get(v_toApplicative_852_, 0);
v_toSeq_857_ = lean_ctor_get(v_toApplicative_852_, 2);
v_toSeqLeft_858_ = lean_ctor_get(v_toApplicative_852_, 3);
v_toSeqRight_859_ = lean_ctor_get(v_toApplicative_852_, 4);
v_isSharedCheck_923_ = !lean_is_exclusive(v_toApplicative_852_);
if (v_isSharedCheck_923_ == 0)
{
lean_object* v_unused_924_; 
v_unused_924_ = lean_ctor_get(v_toApplicative_852_, 1);
lean_dec(v_unused_924_);
v___x_861_ = v_toApplicative_852_;
v_isShared_862_ = v_isSharedCheck_923_;
goto v_resetjp_860_;
}
else
{
lean_inc(v_toSeqRight_859_);
lean_inc(v_toSeqLeft_858_);
lean_inc(v_toSeq_857_);
lean_inc(v_toFunctor_856_);
lean_dec(v_toApplicative_852_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_923_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v___f_863_; lean_object* v___f_864_; lean_object* v___f_865_; lean_object* v___f_866_; lean_object* v___x_867_; lean_object* v___f_868_; lean_object* v___f_869_; lean_object* v___f_870_; lean_object* v___x_872_; 
v___f_863_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__6));
v___f_864_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__7));
lean_inc_ref(v_toFunctor_856_);
v___f_865_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_865_, 0, v_toFunctor_856_);
v___f_866_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_866_, 0, v_toFunctor_856_);
v___x_867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_867_, 0, v___f_865_);
lean_ctor_set(v___x_867_, 1, v___f_866_);
v___f_868_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_868_, 0, v_toSeqRight_859_);
v___f_869_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_869_, 0, v_toSeqLeft_858_);
v___f_870_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_870_, 0, v_toSeq_857_);
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 4, v___f_868_);
lean_ctor_set(v___x_861_, 3, v___f_869_);
lean_ctor_set(v___x_861_, 2, v___f_870_);
lean_ctor_set(v___x_861_, 1, v___f_863_);
lean_ctor_set(v___x_861_, 0, v___x_867_);
v___x_872_ = v___x_861_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_922_; 
v_reuseFailAlloc_922_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_922_, 0, v___x_867_);
lean_ctor_set(v_reuseFailAlloc_922_, 1, v___f_863_);
lean_ctor_set(v_reuseFailAlloc_922_, 2, v___f_870_);
lean_ctor_set(v_reuseFailAlloc_922_, 3, v___f_869_);
lean_ctor_set(v_reuseFailAlloc_922_, 4, v___f_868_);
v___x_872_ = v_reuseFailAlloc_922_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
lean_object* v___x_874_; 
if (v_isShared_855_ == 0)
{
lean_ctor_set(v___x_854_, 1, v___f_864_);
lean_ctor_set(v___x_854_, 0, v___x_872_);
v___x_874_ = v___x_854_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v___x_872_);
lean_ctor_set(v_reuseFailAlloc_921_, 1, v___f_864_);
v___x_874_ = v_reuseFailAlloc_921_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v_mvarId_880_; lean_object* v___x_881_; lean_object* v___x_5160__overap_882_; lean_object* v___x_883_; 
v___x_875_ = l_StateRefT_x27_instMonad___redArg(v___x_874_);
v___x_876_ = l_ReaderT_instMonad___redArg(v___x_875_);
v___x_877_ = l_StateRefT_x27_instMonad___redArg(v___x_876_);
v___x_878_ = l_ReaderT_instMonad___redArg(v___x_877_);
v___x_879_ = l_ReaderT_instMonad___redArg(v___x_878_);
v_mvarId_880_ = lean_ctor_get(v_goal_798_, 1);
lean_inc(v_mvarId_880_);
v___x_881_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_GoalM_runCore___boxed), 13, 3);
lean_closure_set(v___x_881_, 0, lean_box(0));
lean_closure_set(v___x_881_, 1, v_goal_798_);
lean_closure_set(v___x_881_, 2, v_x_784_);
v___x_5160__overap_882_ = l_Lean_MVarId_withContext___redArg(v___x_837_, v___x_879_, v_mvarId_880_, v___x_881_);
lean_inc(v_a_794_);
lean_inc_ref(v_a_793_);
lean_inc(v_a_792_);
lean_inc_ref(v_a_791_);
lean_inc(v_a_790_);
lean_inc_ref(v_a_789_);
lean_inc(v_a_788_);
lean_inc_ref(v_a_787_);
lean_inc(v_a_786_);
v___x_883_ = lean_apply_10(v___x_5160__overap_882_, v_a_786_, v_a_787_, v_a_788_, v_a_789_, v_a_790_, v_a_791_, v_a_792_, v_a_793_, v_a_794_, lean_box(0));
if (lean_obj_tag(v___x_883_) == 0)
{
lean_object* v_a_884_; lean_object* v___x_886_; uint8_t v_isShared_887_; uint8_t v_isSharedCheck_912_; 
v_a_884_ = lean_ctor_get(v___x_883_, 0);
v_isSharedCheck_912_ = !lean_is_exclusive(v___x_883_);
if (v_isSharedCheck_912_ == 0)
{
v___x_886_ = v___x_883_;
v_isShared_887_ = v_isSharedCheck_912_;
goto v_resetjp_885_;
}
else
{
lean_inc(v_a_884_);
lean_dec(v___x_883_);
v___x_886_ = lean_box(0);
v_isShared_887_ = v_isSharedCheck_912_;
goto v_resetjp_885_;
}
v_resetjp_885_:
{
lean_object* v_fst_888_; lean_object* v_snd_889_; lean_object* v___x_891_; 
v_fst_888_ = lean_ctor_get(v_a_884_, 0);
lean_inc(v_fst_888_);
v_snd_889_ = lean_ctor_get(v_a_884_, 1);
lean_inc(v_snd_889_);
lean_dec(v_a_884_);
if (v_isShared_801_ == 0)
{
lean_ctor_set(v___x_800_, 0, v_snd_889_);
v___x_891_ = v___x_800_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_911_; 
v_reuseFailAlloc_911_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_911_, 0, v_snd_889_);
v___x_891_ = v_reuseFailAlloc_911_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
lean_object* v___x_892_; lean_object* v_caches_893_; lean_object* v_typeAnalysis_894_; lean_object* v_hypotheses_895_; uint8_t v_didChange_896_; lean_object* v_eprBvProblem_897_; lean_object* v___x_899_; uint8_t v_isShared_900_; uint8_t v_isSharedCheck_909_; 
v___x_892_ = lean_st_ref_take(v_a_785_);
v_caches_893_ = lean_ctor_get(v___x_892_, 0);
v_typeAnalysis_894_ = lean_ctor_get(v___x_892_, 1);
v_hypotheses_895_ = lean_ctor_get(v___x_892_, 3);
v_didChange_896_ = lean_ctor_get_uint8(v___x_892_, sizeof(void*)*5);
v_eprBvProblem_897_ = lean_ctor_get(v___x_892_, 4);
v_isSharedCheck_909_ = !lean_is_exclusive(v___x_892_);
if (v_isSharedCheck_909_ == 0)
{
lean_object* v_unused_910_; 
v_unused_910_ = lean_ctor_get(v___x_892_, 2);
lean_dec(v_unused_910_);
v___x_899_ = v___x_892_;
v_isShared_900_ = v_isSharedCheck_909_;
goto v_resetjp_898_;
}
else
{
lean_inc(v_eprBvProblem_897_);
lean_inc(v_hypotheses_895_);
lean_inc(v_typeAnalysis_894_);
lean_inc(v_caches_893_);
lean_dec(v___x_892_);
v___x_899_ = lean_box(0);
v_isShared_900_ = v_isSharedCheck_909_;
goto v_resetjp_898_;
}
v_resetjp_898_:
{
lean_object* v___x_902_; 
if (v_isShared_900_ == 0)
{
lean_ctor_set(v___x_899_, 2, v___x_891_);
v___x_902_ = v___x_899_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_908_; 
v_reuseFailAlloc_908_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_908_, 0, v_caches_893_);
lean_ctor_set(v_reuseFailAlloc_908_, 1, v_typeAnalysis_894_);
lean_ctor_set(v_reuseFailAlloc_908_, 2, v___x_891_);
lean_ctor_set(v_reuseFailAlloc_908_, 3, v_hypotheses_895_);
lean_ctor_set(v_reuseFailAlloc_908_, 4, v_eprBvProblem_897_);
lean_ctor_set_uint8(v_reuseFailAlloc_908_, sizeof(void*)*5, v_didChange_896_);
v___x_902_ = v_reuseFailAlloc_908_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_906_; 
v___x_903_ = lean_st_ref_put(v_a_785_, v___x_902_);
v___x_904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_904_, 0, v_fst_888_);
if (v_isShared_887_ == 0)
{
lean_ctor_set(v___x_886_, 0, v___x_904_);
v___x_906_ = v___x_886_;
goto v_reusejp_905_;
}
else
{
lean_object* v_reuseFailAlloc_907_; 
v_reuseFailAlloc_907_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_907_, 0, v___x_904_);
v___x_906_ = v_reuseFailAlloc_907_;
goto v_reusejp_905_;
}
v_reusejp_905_:
{
return v___x_906_;
}
}
}
}
}
}
else
{
lean_object* v_a_913_; lean_object* v___x_915_; uint8_t v_isShared_916_; uint8_t v_isSharedCheck_920_; 
lean_del_object(v___x_800_);
v_a_913_ = lean_ctor_get(v___x_883_, 0);
v_isSharedCheck_920_ = !lean_is_exclusive(v___x_883_);
if (v_isSharedCheck_920_ == 0)
{
v___x_915_ = v___x_883_;
v_isShared_916_ = v_isSharedCheck_920_;
goto v_resetjp_914_;
}
else
{
lean_inc(v_a_913_);
lean_dec(v___x_883_);
v___x_915_ = lean_box(0);
v_isShared_916_ = v_isSharedCheck_920_;
goto v_resetjp_914_;
}
v_resetjp_914_:
{
lean_object* v___x_918_; 
if (v_isShared_916_ == 0)
{
v___x_918_ = v___x_915_;
goto v_reusejp_917_;
}
else
{
lean_object* v_reuseFailAlloc_919_; 
v_reuseFailAlloc_919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_919_, 0, v_a_913_);
v___x_918_ = v_reuseFailAlloc_919_;
goto v_reusejp_917_;
}
v_reusejp_917_:
{
return v___x_918_;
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
lean_object* v___x_928_; lean_object* v___x_929_; 
lean_dec_ref(v_target_797_);
lean_dec_ref(v_x_784_);
v___x_928_ = lean_box(0);
v___x_929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_929_, 0, v___x_928_);
return v___x_929_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___boxed(lean_object* v_x_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_){
_start:
{
lean_object* v_res_942_; 
v_res_942_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg(v_x_930_, v_a_931_, v_a_932_, v_a_933_, v_a_934_, v_a_935_, v_a_936_, v_a_937_, v_a_938_, v_a_939_, v_a_940_);
lean_dec(v_a_940_);
lean_dec_ref(v_a_939_);
lean_dec(v_a_938_);
lean_dec_ref(v_a_937_);
lean_dec(v_a_936_);
lean_dec_ref(v_a_935_);
lean_dec(v_a_934_);
lean_dec_ref(v_a_933_);
lean_dec(v_a_932_);
lean_dec(v_a_931_);
return v_res_942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal(lean_object* v_00_u03b1_943_, lean_object* v_x_944_, lean_object* v_a_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_){
_start:
{
lean_object* v___x_957_; lean_object* v_target_958_; 
v___x_957_ = lean_st_ref_get(v_a_946_);
v_target_958_ = lean_ctor_get(v___x_957_, 2);
lean_inc_ref(v_target_958_);
lean_dec(v___x_957_);
if (lean_obj_tag(v_target_958_) == 2)
{
lean_object* v_goal_959_; lean_object* v___x_961_; uint8_t v_isShared_962_; uint8_t v_isSharedCheck_1088_; 
v_goal_959_ = lean_ctor_get(v_target_958_, 0);
v_isSharedCheck_1088_ = !lean_is_exclusive(v_target_958_);
if (v_isSharedCheck_1088_ == 0)
{
v___x_961_ = v_target_958_;
v_isShared_962_ = v_isSharedCheck_1088_;
goto v_resetjp_960_;
}
else
{
lean_inc(v_goal_959_);
lean_dec(v_target_958_);
v___x_961_ = lean_box(0);
v_isShared_962_ = v_isSharedCheck_1088_;
goto v_resetjp_960_;
}
v_resetjp_960_:
{
lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v_toApplicative_966_; lean_object* v_toFunctor_967_; lean_object* v_toSeq_968_; lean_object* v_toSeqLeft_969_; lean_object* v_toSeqRight_970_; lean_object* v___f_971_; lean_object* v___f_972_; lean_object* v___f_973_; lean_object* v___f_974_; lean_object* v___x_975_; lean_object* v___f_976_; lean_object* v___f_977_; lean_object* v___f_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___f_984_; lean_object* v___f_985_; lean_object* v___x_986_; lean_object* v___f_987_; lean_object* v___f_988_; lean_object* v___x_989_; lean_object* v___f_990_; lean_object* v___f_991_; lean_object* v___x_992_; lean_object* v___f_993_; lean_object* v___f_994_; lean_object* v___x_995_; lean_object* v___f_996_; lean_object* v___f_997_; lean_object* v___x_998_; lean_object* v_toApplicative_999_; lean_object* v_toFunctor_1000_; lean_object* v_toSeq_1001_; lean_object* v_toSeqLeft_1002_; lean_object* v_toSeqRight_1003_; lean_object* v___f_1004_; lean_object* v___f_1005_; lean_object* v___x_1006_; lean_object* v___f_1007_; lean_object* v___f_1008_; lean_object* v___f_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v_toApplicative_1013_; lean_object* v___x_1015_; uint8_t v_isShared_1016_; uint8_t v_isSharedCheck_1086_; 
v___x_963_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__0);
v___x_964_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__1);
v___x_965_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3);
v_toApplicative_966_ = lean_ctor_get(v___x_965_, 0);
v_toFunctor_967_ = lean_ctor_get(v_toApplicative_966_, 0);
v_toSeq_968_ = lean_ctor_get(v_toApplicative_966_, 2);
v_toSeqLeft_969_ = lean_ctor_get(v_toApplicative_966_, 3);
v_toSeqRight_970_ = lean_ctor_get(v_toApplicative_966_, 4);
v___f_971_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__4));
v___f_972_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__5));
lean_inc_ref_n(v_toFunctor_967_, 2);
v___f_973_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_973_, 0, v_toFunctor_967_);
v___f_974_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_974_, 0, v_toFunctor_967_);
v___x_975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_975_, 0, v___f_973_);
lean_ctor_set(v___x_975_, 1, v___f_974_);
lean_inc(v_toSeqRight_970_);
v___f_976_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_976_, 0, v_toSeqRight_970_);
lean_inc(v_toSeqLeft_969_);
v___f_977_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_977_, 0, v_toSeqLeft_969_);
lean_inc(v_toSeq_968_);
v___f_978_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_978_, 0, v_toSeq_968_);
v___x_979_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_979_, 0, v___x_975_);
lean_ctor_set(v___x_979_, 1, v___f_971_);
lean_ctor_set(v___x_979_, 2, v___f_978_);
lean_ctor_set(v___x_979_, 3, v___f_977_);
lean_ctor_set(v___x_979_, 4, v___f_976_);
v___x_980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_980_, 0, v___x_979_);
lean_ctor_set(v___x_980_, 1, v___f_972_);
v___x_981_ = l_StateRefT_x27_instMonad___redArg(v___x_980_);
v___x_982_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 3);
lean_closure_set(v___x_982_, 0, lean_box(0));
lean_closure_set(v___x_982_, 1, lean_box(0));
lean_closure_set(v___x_982_, 2, v___x_981_);
v___x_983_ = l_instMonadControlTOfPure___redArg(v___x_982_);
lean_inc_ref(v___x_983_);
v___f_984_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_984_, 0, v___x_964_);
lean_closure_set(v___f_984_, 1, v___x_983_);
v___f_985_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_985_, 0, v___x_964_);
lean_closure_set(v___f_985_, 1, v___x_983_);
v___x_986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_986_, 0, v___f_984_);
lean_ctor_set(v___x_986_, 1, v___f_985_);
lean_inc_ref(v___x_986_);
v___f_987_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_987_, 0, v___x_963_);
lean_closure_set(v___f_987_, 1, v___x_986_);
v___f_988_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_988_, 0, v___x_963_);
lean_closure_set(v___f_988_, 1, v___x_986_);
v___x_989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_989_, 0, v___f_987_);
lean_ctor_set(v___x_989_, 1, v___f_988_);
lean_inc_ref(v___x_989_);
v___f_990_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_990_, 0, v___x_964_);
lean_closure_set(v___f_990_, 1, v___x_989_);
v___f_991_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_991_, 0, v___x_964_);
lean_closure_set(v___f_991_, 1, v___x_989_);
v___x_992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_992_, 0, v___f_990_);
lean_ctor_set(v___x_992_, 1, v___f_991_);
lean_inc_ref(v___x_992_);
v___f_993_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_993_, 0, v___x_963_);
lean_closure_set(v___f_993_, 1, v___x_992_);
v___f_994_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_994_, 0, v___x_963_);
lean_closure_set(v___f_994_, 1, v___x_992_);
v___x_995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_995_, 0, v___f_993_);
lean_ctor_set(v___x_995_, 1, v___f_994_);
lean_inc_ref(v___x_995_);
v___f_996_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_996_, 0, v___x_963_);
lean_closure_set(v___f_996_, 1, v___x_995_);
v___f_997_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_997_, 0, v___x_963_);
lean_closure_set(v___f_997_, 1, v___x_995_);
v___x_998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_998_, 0, v___f_996_);
lean_ctor_set(v___x_998_, 1, v___f_997_);
v_toApplicative_999_ = lean_ctor_get(v___x_965_, 0);
v_toFunctor_1000_ = lean_ctor_get(v_toApplicative_999_, 0);
v_toSeq_1001_ = lean_ctor_get(v_toApplicative_999_, 2);
v_toSeqLeft_1002_ = lean_ctor_get(v_toApplicative_999_, 3);
v_toSeqRight_1003_ = lean_ctor_get(v_toApplicative_999_, 4);
lean_inc_ref_n(v_toFunctor_1000_, 2);
v___f_1004_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1004_, 0, v_toFunctor_1000_);
v___f_1005_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1005_, 0, v_toFunctor_1000_);
v___x_1006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1006_, 0, v___f_1004_);
lean_ctor_set(v___x_1006_, 1, v___f_1005_);
lean_inc(v_toSeqRight_1003_);
v___f_1007_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1007_, 0, v_toSeqRight_1003_);
lean_inc(v_toSeqLeft_1002_);
v___f_1008_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1008_, 0, v_toSeqLeft_1002_);
lean_inc(v_toSeq_1001_);
v___f_1009_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1009_, 0, v_toSeq_1001_);
v___x_1010_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1006_);
lean_ctor_set(v___x_1010_, 1, v___f_971_);
lean_ctor_set(v___x_1010_, 2, v___f_1009_);
lean_ctor_set(v___x_1010_, 3, v___f_1008_);
lean_ctor_set(v___x_1010_, 4, v___f_1007_);
v___x_1011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___x_1010_);
lean_ctor_set(v___x_1011_, 1, v___f_972_);
v___x_1012_ = l_StateRefT_x27_instMonad___redArg(v___x_1011_);
v_toApplicative_1013_ = lean_ctor_get(v___x_1012_, 0);
v_isSharedCheck_1086_ = !lean_is_exclusive(v___x_1012_);
if (v_isSharedCheck_1086_ == 0)
{
lean_object* v_unused_1087_; 
v_unused_1087_ = lean_ctor_get(v___x_1012_, 1);
lean_dec(v_unused_1087_);
v___x_1015_ = v___x_1012_;
v_isShared_1016_ = v_isSharedCheck_1086_;
goto v_resetjp_1014_;
}
else
{
lean_inc(v_toApplicative_1013_);
lean_dec(v___x_1012_);
v___x_1015_ = lean_box(0);
v_isShared_1016_ = v_isSharedCheck_1086_;
goto v_resetjp_1014_;
}
v_resetjp_1014_:
{
lean_object* v_toFunctor_1017_; lean_object* v_toSeq_1018_; lean_object* v_toSeqLeft_1019_; lean_object* v_toSeqRight_1020_; lean_object* v___x_1022_; uint8_t v_isShared_1023_; uint8_t v_isSharedCheck_1084_; 
v_toFunctor_1017_ = lean_ctor_get(v_toApplicative_1013_, 0);
v_toSeq_1018_ = lean_ctor_get(v_toApplicative_1013_, 2);
v_toSeqLeft_1019_ = lean_ctor_get(v_toApplicative_1013_, 3);
v_toSeqRight_1020_ = lean_ctor_get(v_toApplicative_1013_, 4);
v_isSharedCheck_1084_ = !lean_is_exclusive(v_toApplicative_1013_);
if (v_isSharedCheck_1084_ == 0)
{
lean_object* v_unused_1085_; 
v_unused_1085_ = lean_ctor_get(v_toApplicative_1013_, 1);
lean_dec(v_unused_1085_);
v___x_1022_ = v_toApplicative_1013_;
v_isShared_1023_ = v_isSharedCheck_1084_;
goto v_resetjp_1021_;
}
else
{
lean_inc(v_toSeqRight_1020_);
lean_inc(v_toSeqLeft_1019_);
lean_inc(v_toSeq_1018_);
lean_inc(v_toFunctor_1017_);
lean_dec(v_toApplicative_1013_);
v___x_1022_ = lean_box(0);
v_isShared_1023_ = v_isSharedCheck_1084_;
goto v_resetjp_1021_;
}
v_resetjp_1021_:
{
lean_object* v___f_1024_; lean_object* v___f_1025_; lean_object* v___f_1026_; lean_object* v___f_1027_; lean_object* v___x_1028_; lean_object* v___f_1029_; lean_object* v___f_1030_; lean_object* v___f_1031_; lean_object* v___x_1033_; 
v___f_1024_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__6));
v___f_1025_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__7));
lean_inc_ref(v_toFunctor_1017_);
v___f_1026_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1026_, 0, v_toFunctor_1017_);
v___f_1027_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1027_, 0, v_toFunctor_1017_);
v___x_1028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1028_, 0, v___f_1026_);
lean_ctor_set(v___x_1028_, 1, v___f_1027_);
v___f_1029_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1029_, 0, v_toSeqRight_1020_);
v___f_1030_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1030_, 0, v_toSeqLeft_1019_);
v___f_1031_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1031_, 0, v_toSeq_1018_);
if (v_isShared_1023_ == 0)
{
lean_ctor_set(v___x_1022_, 4, v___f_1029_);
lean_ctor_set(v___x_1022_, 3, v___f_1030_);
lean_ctor_set(v___x_1022_, 2, v___f_1031_);
lean_ctor_set(v___x_1022_, 1, v___f_1024_);
lean_ctor_set(v___x_1022_, 0, v___x_1028_);
v___x_1033_ = v___x_1022_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1083_; 
v_reuseFailAlloc_1083_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1083_, 0, v___x_1028_);
lean_ctor_set(v_reuseFailAlloc_1083_, 1, v___f_1024_);
lean_ctor_set(v_reuseFailAlloc_1083_, 2, v___f_1031_);
lean_ctor_set(v_reuseFailAlloc_1083_, 3, v___f_1030_);
lean_ctor_set(v_reuseFailAlloc_1083_, 4, v___f_1029_);
v___x_1033_ = v_reuseFailAlloc_1083_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
lean_object* v___x_1035_; 
if (v_isShared_1016_ == 0)
{
lean_ctor_set(v___x_1015_, 1, v___f_1025_);
lean_ctor_set(v___x_1015_, 0, v___x_1033_);
v___x_1035_ = v___x_1015_;
goto v_reusejp_1034_;
}
else
{
lean_object* v_reuseFailAlloc_1082_; 
v_reuseFailAlloc_1082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1082_, 0, v___x_1033_);
lean_ctor_set(v_reuseFailAlloc_1082_, 1, v___f_1025_);
v___x_1035_ = v_reuseFailAlloc_1082_;
goto v_reusejp_1034_;
}
v_reusejp_1034_:
{
lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v_mvarId_1041_; lean_object* v___x_1042_; lean_object* v___x_5231__overap_1043_; lean_object* v___x_1044_; 
v___x_1036_ = l_StateRefT_x27_instMonad___redArg(v___x_1035_);
v___x_1037_ = l_ReaderT_instMonad___redArg(v___x_1036_);
v___x_1038_ = l_StateRefT_x27_instMonad___redArg(v___x_1037_);
v___x_1039_ = l_ReaderT_instMonad___redArg(v___x_1038_);
v___x_1040_ = l_ReaderT_instMonad___redArg(v___x_1039_);
v_mvarId_1041_ = lean_ctor_get(v_goal_959_, 1);
lean_inc(v_mvarId_1041_);
v___x_1042_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_GoalM_runCore___boxed), 13, 3);
lean_closure_set(v___x_1042_, 0, lean_box(0));
lean_closure_set(v___x_1042_, 1, v_goal_959_);
lean_closure_set(v___x_1042_, 2, v_x_944_);
v___x_5231__overap_1043_ = l_Lean_MVarId_withContext___redArg(v___x_998_, v___x_1040_, v_mvarId_1041_, v___x_1042_);
lean_inc(v_a_955_);
lean_inc_ref(v_a_954_);
lean_inc(v_a_953_);
lean_inc_ref(v_a_952_);
lean_inc(v_a_951_);
lean_inc_ref(v_a_950_);
lean_inc(v_a_949_);
lean_inc_ref(v_a_948_);
lean_inc(v_a_947_);
v___x_1044_ = lean_apply_10(v___x_5231__overap_1043_, v_a_947_, v_a_948_, v_a_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, lean_box(0));
if (lean_obj_tag(v___x_1044_) == 0)
{
lean_object* v_a_1045_; lean_object* v___x_1047_; uint8_t v_isShared_1048_; uint8_t v_isSharedCheck_1073_; 
v_a_1045_ = lean_ctor_get(v___x_1044_, 0);
v_isSharedCheck_1073_ = !lean_is_exclusive(v___x_1044_);
if (v_isSharedCheck_1073_ == 0)
{
v___x_1047_ = v___x_1044_;
v_isShared_1048_ = v_isSharedCheck_1073_;
goto v_resetjp_1046_;
}
else
{
lean_inc(v_a_1045_);
lean_dec(v___x_1044_);
v___x_1047_ = lean_box(0);
v_isShared_1048_ = v_isSharedCheck_1073_;
goto v_resetjp_1046_;
}
v_resetjp_1046_:
{
lean_object* v_fst_1049_; lean_object* v_snd_1050_; lean_object* v___x_1052_; 
v_fst_1049_ = lean_ctor_get(v_a_1045_, 0);
lean_inc(v_fst_1049_);
v_snd_1050_ = lean_ctor_get(v_a_1045_, 1);
lean_inc(v_snd_1050_);
lean_dec(v_a_1045_);
if (v_isShared_962_ == 0)
{
lean_ctor_set(v___x_961_, 0, v_snd_1050_);
v___x_1052_ = v___x_961_;
goto v_reusejp_1051_;
}
else
{
lean_object* v_reuseFailAlloc_1072_; 
v_reuseFailAlloc_1072_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1072_, 0, v_snd_1050_);
v___x_1052_ = v_reuseFailAlloc_1072_;
goto v_reusejp_1051_;
}
v_reusejp_1051_:
{
lean_object* v___x_1053_; lean_object* v_caches_1054_; lean_object* v_typeAnalysis_1055_; lean_object* v_hypotheses_1056_; uint8_t v_didChange_1057_; lean_object* v_eprBvProblem_1058_; lean_object* v___x_1060_; uint8_t v_isShared_1061_; uint8_t v_isSharedCheck_1070_; 
v___x_1053_ = lean_st_ref_take(v_a_946_);
v_caches_1054_ = lean_ctor_get(v___x_1053_, 0);
v_typeAnalysis_1055_ = lean_ctor_get(v___x_1053_, 1);
v_hypotheses_1056_ = lean_ctor_get(v___x_1053_, 3);
v_didChange_1057_ = lean_ctor_get_uint8(v___x_1053_, sizeof(void*)*5);
v_eprBvProblem_1058_ = lean_ctor_get(v___x_1053_, 4);
v_isSharedCheck_1070_ = !lean_is_exclusive(v___x_1053_);
if (v_isSharedCheck_1070_ == 0)
{
lean_object* v_unused_1071_; 
v_unused_1071_ = lean_ctor_get(v___x_1053_, 2);
lean_dec(v_unused_1071_);
v___x_1060_ = v___x_1053_;
v_isShared_1061_ = v_isSharedCheck_1070_;
goto v_resetjp_1059_;
}
else
{
lean_inc(v_eprBvProblem_1058_);
lean_inc(v_hypotheses_1056_);
lean_inc(v_typeAnalysis_1055_);
lean_inc(v_caches_1054_);
lean_dec(v___x_1053_);
v___x_1060_ = lean_box(0);
v_isShared_1061_ = v_isSharedCheck_1070_;
goto v_resetjp_1059_;
}
v_resetjp_1059_:
{
lean_object* v___x_1063_; 
if (v_isShared_1061_ == 0)
{
lean_ctor_set(v___x_1060_, 2, v___x_1052_);
v___x_1063_ = v___x_1060_;
goto v_reusejp_1062_;
}
else
{
lean_object* v_reuseFailAlloc_1069_; 
v_reuseFailAlloc_1069_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1069_, 0, v_caches_1054_);
lean_ctor_set(v_reuseFailAlloc_1069_, 1, v_typeAnalysis_1055_);
lean_ctor_set(v_reuseFailAlloc_1069_, 2, v___x_1052_);
lean_ctor_set(v_reuseFailAlloc_1069_, 3, v_hypotheses_1056_);
lean_ctor_set(v_reuseFailAlloc_1069_, 4, v_eprBvProblem_1058_);
lean_ctor_set_uint8(v_reuseFailAlloc_1069_, sizeof(void*)*5, v_didChange_1057_);
v___x_1063_ = v_reuseFailAlloc_1069_;
goto v_reusejp_1062_;
}
v_reusejp_1062_:
{
lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1067_; 
v___x_1064_ = lean_st_ref_put(v_a_946_, v___x_1063_);
v___x_1065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1065_, 0, v_fst_1049_);
if (v_isShared_1048_ == 0)
{
lean_ctor_set(v___x_1047_, 0, v___x_1065_);
v___x_1067_ = v___x_1047_;
goto v_reusejp_1066_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v___x_1065_);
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
}
}
else
{
lean_object* v_a_1074_; lean_object* v___x_1076_; uint8_t v_isShared_1077_; uint8_t v_isSharedCheck_1081_; 
lean_del_object(v___x_961_);
v_a_1074_ = lean_ctor_get(v___x_1044_, 0);
v_isSharedCheck_1081_ = !lean_is_exclusive(v___x_1044_);
if (v_isSharedCheck_1081_ == 0)
{
v___x_1076_ = v___x_1044_;
v_isShared_1077_ = v_isSharedCheck_1081_;
goto v_resetjp_1075_;
}
else
{
lean_inc(v_a_1074_);
lean_dec(v___x_1044_);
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
}
}
}
}
}
else
{
lean_object* v___x_1089_; lean_object* v___x_1090_; 
lean_dec_ref(v_target_958_);
lean_dec_ref(v_x_944_);
v___x_1089_ = lean_box(0);
v___x_1090_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1090_, 0, v___x_1089_);
return v___x_1090_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___boxed(lean_object* v_00_u03b1_1091_, lean_object* v_x_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_){
_start:
{
lean_object* v_res_1105_; 
v_res_1105_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal(v_00_u03b1_1091_, v_x_1092_, v_a_1093_, v_a_1094_, v_a_1095_, v_a_1096_, v_a_1097_, v_a_1098_, v_a_1099_, v_a_1100_, v_a_1101_, v_a_1102_, v_a_1103_);
lean_dec(v_a_1103_);
lean_dec_ref(v_a_1102_);
lean_dec(v_a_1101_);
lean_dec_ref(v_a_1100_);
lean_dec(v_a_1099_);
lean_dec_ref(v_a_1098_);
lean_dec(v_a_1097_);
lean_dec_ref(v_a_1096_);
lean_dec(v_a_1095_);
lean_dec(v_a_1094_);
lean_dec_ref(v_a_1093_);
return v_res_1105_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg___lam__0(lean_object* v_x_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_){
_start:
{
lean_object* v___x_1117_; 
lean_inc(v___y_1111_);
lean_inc_ref(v___y_1110_);
lean_inc(v___y_1109_);
lean_inc_ref(v___y_1108_);
lean_inc(v___y_1107_);
v___x_1117_ = lean_apply_10(v_x_1106_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_, lean_box(0));
return v___x_1117_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg___lam__0___boxed(lean_object* v_x_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_){
_start:
{
lean_object* v_res_1129_; 
v_res_1129_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg___lam__0(v_x_1118_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_);
lean_dec(v___y_1123_);
lean_dec_ref(v___y_1122_);
lean_dec(v___y_1121_);
lean_dec_ref(v___y_1120_);
lean_dec(v___y_1119_);
return v_res_1129_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg(lean_object* v_mvarId_1130_, lean_object* v_x_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_){
_start:
{
lean_object* v___f_1142_; lean_object* v___x_1143_; 
lean_inc(v___y_1136_);
lean_inc_ref(v___y_1135_);
lean_inc(v___y_1134_);
lean_inc_ref(v___y_1133_);
lean_inc(v___y_1132_);
v___f_1142_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_1142_, 0, v_x_1131_);
lean_closure_set(v___f_1142_, 1, v___y_1132_);
lean_closure_set(v___f_1142_, 2, v___y_1133_);
lean_closure_set(v___f_1142_, 3, v___y_1134_);
lean_closure_set(v___f_1142_, 4, v___y_1135_);
lean_closure_set(v___f_1142_, 5, v___y_1136_);
v___x_1143_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1130_, v___f_1142_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_);
if (lean_obj_tag(v___x_1143_) == 0)
{
return v___x_1143_;
}
else
{
lean_object* v_a_1144_; lean_object* v___x_1146_; uint8_t v_isShared_1147_; uint8_t v_isSharedCheck_1151_; 
v_a_1144_ = lean_ctor_get(v___x_1143_, 0);
v_isSharedCheck_1151_ = !lean_is_exclusive(v___x_1143_);
if (v_isSharedCheck_1151_ == 0)
{
v___x_1146_ = v___x_1143_;
v_isShared_1147_ = v_isSharedCheck_1151_;
goto v_resetjp_1145_;
}
else
{
lean_inc(v_a_1144_);
lean_dec(v___x_1143_);
v___x_1146_ = lean_box(0);
v_isShared_1147_ = v_isSharedCheck_1151_;
goto v_resetjp_1145_;
}
v_resetjp_1145_:
{
lean_object* v___x_1149_; 
if (v_isShared_1147_ == 0)
{
v___x_1149_ = v___x_1146_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1150_; 
v_reuseFailAlloc_1150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1150_, 0, v_a_1144_);
v___x_1149_ = v_reuseFailAlloc_1150_;
goto v_reusejp_1148_;
}
v_reusejp_1148_:
{
return v___x_1149_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg___boxed(lean_object* v_mvarId_1152_, lean_object* v_x_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_){
_start:
{
lean_object* v_res_1164_; 
v_res_1164_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg(v_mvarId_1152_, v_x_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_);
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
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0(lean_object* v_00_u03b1_1165_, lean_object* v_mvarId_1166_, lean_object* v_x_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_){
_start:
{
lean_object* v___x_1178_; 
v___x_1178_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg(v_mvarId_1166_, v_x_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_, v___y_1176_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___boxed(lean_object* v_00_u03b1_1179_, lean_object* v_mvarId_1180_, lean_object* v_x_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_){
_start:
{
lean_object* v_res_1192_; 
v_res_1192_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0(v_00_u03b1_1179_, v_mvarId_1180_, v_x_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_);
lean_dec(v___y_1190_);
lean_dec_ref(v___y_1189_);
lean_dec(v___y_1188_);
lean_dec_ref(v___y_1187_);
lean_dec(v___y_1186_);
lean_dec_ref(v___y_1185_);
lean_dec(v___y_1184_);
lean_dec_ref(v___y_1183_);
lean_dec(v___y_1182_);
return v_res_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg___lam__0(lean_object* v_goal_1193_, lean_object* v_falseProof_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_){
_start:
{
lean_object* v___x_1205_; lean_object* v___x_1206_; 
v___x_1205_ = lean_st_mk_ref(v_goal_1193_);
v___x_1206_ = l_Lean_Meta_Grind_closeGoal(v_falseProof_1194_, v___x_1205_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_);
if (lean_obj_tag(v___x_1206_) == 0)
{
lean_object* v_a_1207_; lean_object* v___x_1209_; uint8_t v_isShared_1210_; uint8_t v_isSharedCheck_1216_; 
v_a_1207_ = lean_ctor_get(v___x_1206_, 0);
v_isSharedCheck_1216_ = !lean_is_exclusive(v___x_1206_);
if (v_isSharedCheck_1216_ == 0)
{
v___x_1209_ = v___x_1206_;
v_isShared_1210_ = v_isSharedCheck_1216_;
goto v_resetjp_1208_;
}
else
{
lean_inc(v_a_1207_);
lean_dec(v___x_1206_);
v___x_1209_ = lean_box(0);
v_isShared_1210_ = v_isSharedCheck_1216_;
goto v_resetjp_1208_;
}
v_resetjp_1208_:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1214_; 
v___x_1211_ = lean_st_ref_get(v___x_1205_);
lean_dec(v___x_1205_);
v___x_1212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1212_, 0, v_a_1207_);
lean_ctor_set(v___x_1212_, 1, v___x_1211_);
if (v_isShared_1210_ == 0)
{
lean_ctor_set(v___x_1209_, 0, v___x_1212_);
v___x_1214_ = v___x_1209_;
goto v_reusejp_1213_;
}
else
{
lean_object* v_reuseFailAlloc_1215_; 
v_reuseFailAlloc_1215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1215_, 0, v___x_1212_);
v___x_1214_ = v_reuseFailAlloc_1215_;
goto v_reusejp_1213_;
}
v_reusejp_1213_:
{
return v___x_1214_;
}
}
}
else
{
lean_object* v_a_1217_; lean_object* v___x_1219_; uint8_t v_isShared_1220_; uint8_t v_isSharedCheck_1224_; 
lean_dec(v___x_1205_);
v_a_1217_ = lean_ctor_get(v___x_1206_, 0);
v_isSharedCheck_1224_ = !lean_is_exclusive(v___x_1206_);
if (v_isSharedCheck_1224_ == 0)
{
v___x_1219_ = v___x_1206_;
v_isShared_1220_ = v_isSharedCheck_1224_;
goto v_resetjp_1218_;
}
else
{
lean_inc(v_a_1217_);
lean_dec(v___x_1206_);
v___x_1219_ = lean_box(0);
v_isShared_1220_ = v_isSharedCheck_1224_;
goto v_resetjp_1218_;
}
v_resetjp_1218_:
{
lean_object* v___x_1222_; 
if (v_isShared_1220_ == 0)
{
v___x_1222_ = v___x_1219_;
goto v_reusejp_1221_;
}
else
{
lean_object* v_reuseFailAlloc_1223_; 
v_reuseFailAlloc_1223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1223_, 0, v_a_1217_);
v___x_1222_ = v_reuseFailAlloc_1223_;
goto v_reusejp_1221_;
}
v_reusejp_1221_:
{
return v___x_1222_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg___lam__0___boxed(lean_object* v_goal_1225_, lean_object* v_falseProof_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_){
_start:
{
lean_object* v_res_1237_; 
v_res_1237_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg___lam__0(v_goal_1225_, v_falseProof_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_);
lean_dec(v___y_1235_);
lean_dec_ref(v___y_1234_);
lean_dec(v___y_1233_);
lean_dec_ref(v___y_1232_);
lean_dec(v___y_1231_);
lean_dec_ref(v___y_1230_);
lean_dec(v___y_1229_);
lean_dec_ref(v___y_1228_);
lean_dec(v___y_1227_);
return v_res_1237_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(lean_object* v_falseProof_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_){
_start:
{
lean_object* v___x_1250_; lean_object* v_target_1251_; 
v___x_1250_ = lean_st_ref_get(v_a_1239_);
v_target_1251_ = lean_ctor_get(v___x_1250_, 2);
lean_inc_ref(v_target_1251_);
lean_dec(v___x_1250_);
if (lean_obj_tag(v_target_1251_) == 2)
{
lean_object* v___x_1253_; uint8_t v_isShared_1254_; uint8_t v_isSharedCheck_1304_; 
v_isSharedCheck_1304_ = !lean_is_exclusive(v_target_1251_);
if (v_isSharedCheck_1304_ == 0)
{
lean_object* v_unused_1305_; 
v_unused_1305_ = lean_ctor_get(v_target_1251_, 0);
lean_dec(v_unused_1305_);
v___x_1253_ = v_target_1251_;
v_isShared_1254_ = v_isSharedCheck_1304_;
goto v_resetjp_1252_;
}
else
{
lean_dec(v_target_1251_);
v___x_1253_ = lean_box(0);
v_isShared_1254_ = v_isSharedCheck_1304_;
goto v_resetjp_1252_;
}
v_resetjp_1252_:
{
lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v_target_1257_; 
v___x_1255_ = lean_box(0);
v___x_1256_ = lean_st_ref_get(v_a_1239_);
v_target_1257_ = lean_ctor_get(v___x_1256_, 2);
lean_inc_ref(v_target_1257_);
lean_dec(v___x_1256_);
if (lean_obj_tag(v_target_1257_) == 2)
{
lean_object* v_goal_1258_; lean_object* v___x_1260_; uint8_t v_isShared_1261_; uint8_t v_isSharedCheck_1300_; 
lean_del_object(v___x_1253_);
v_goal_1258_ = lean_ctor_get(v_target_1257_, 0);
v_isSharedCheck_1300_ = !lean_is_exclusive(v_target_1257_);
if (v_isSharedCheck_1300_ == 0)
{
v___x_1260_ = v_target_1257_;
v_isShared_1261_ = v_isSharedCheck_1300_;
goto v_resetjp_1259_;
}
else
{
lean_inc(v_goal_1258_);
lean_dec(v_target_1257_);
v___x_1260_ = lean_box(0);
v_isShared_1261_ = v_isSharedCheck_1300_;
goto v_resetjp_1259_;
}
v_resetjp_1259_:
{
lean_object* v_mvarId_1262_; lean_object* v___f_1263_; lean_object* v___x_1264_; 
v_mvarId_1262_ = lean_ctor_get(v_goal_1258_, 1);
lean_inc(v_mvarId_1262_);
v___f_1263_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg___lam__0___boxed), 12, 2);
lean_closure_set(v___f_1263_, 0, v_goal_1258_);
lean_closure_set(v___f_1263_, 1, v_falseProof_1238_);
v___x_1264_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget_spec__0___redArg(v_mvarId_1262_, v___f_1263_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_);
if (lean_obj_tag(v___x_1264_) == 0)
{
lean_object* v_a_1265_; lean_object* v___x_1267_; uint8_t v_isShared_1268_; uint8_t v_isSharedCheck_1291_; 
v_a_1265_ = lean_ctor_get(v___x_1264_, 0);
v_isSharedCheck_1291_ = !lean_is_exclusive(v___x_1264_);
if (v_isSharedCheck_1291_ == 0)
{
v___x_1267_ = v___x_1264_;
v_isShared_1268_ = v_isSharedCheck_1291_;
goto v_resetjp_1266_;
}
else
{
lean_inc(v_a_1265_);
lean_dec(v___x_1264_);
v___x_1267_ = lean_box(0);
v_isShared_1268_ = v_isSharedCheck_1291_;
goto v_resetjp_1266_;
}
v_resetjp_1266_:
{
lean_object* v_snd_1269_; lean_object* v___x_1271_; 
v_snd_1269_ = lean_ctor_get(v_a_1265_, 1);
lean_inc(v_snd_1269_);
lean_dec(v_a_1265_);
if (v_isShared_1261_ == 0)
{
lean_ctor_set(v___x_1260_, 0, v_snd_1269_);
v___x_1271_ = v___x_1260_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1290_; 
v_reuseFailAlloc_1290_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1290_, 0, v_snd_1269_);
v___x_1271_ = v_reuseFailAlloc_1290_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
lean_object* v___x_1272_; lean_object* v_caches_1273_; lean_object* v_typeAnalysis_1274_; lean_object* v_hypotheses_1275_; uint8_t v_didChange_1276_; lean_object* v_eprBvProblem_1277_; lean_object* v___x_1279_; uint8_t v_isShared_1280_; uint8_t v_isSharedCheck_1288_; 
v___x_1272_ = lean_st_ref_take(v_a_1239_);
v_caches_1273_ = lean_ctor_get(v___x_1272_, 0);
v_typeAnalysis_1274_ = lean_ctor_get(v___x_1272_, 1);
v_hypotheses_1275_ = lean_ctor_get(v___x_1272_, 3);
v_didChange_1276_ = lean_ctor_get_uint8(v___x_1272_, sizeof(void*)*5);
v_eprBvProblem_1277_ = lean_ctor_get(v___x_1272_, 4);
v_isSharedCheck_1288_ = !lean_is_exclusive(v___x_1272_);
if (v_isSharedCheck_1288_ == 0)
{
lean_object* v_unused_1289_; 
v_unused_1289_ = lean_ctor_get(v___x_1272_, 2);
lean_dec(v_unused_1289_);
v___x_1279_ = v___x_1272_;
v_isShared_1280_ = v_isSharedCheck_1288_;
goto v_resetjp_1278_;
}
else
{
lean_inc(v_eprBvProblem_1277_);
lean_inc(v_hypotheses_1275_);
lean_inc(v_typeAnalysis_1274_);
lean_inc(v_caches_1273_);
lean_dec(v___x_1272_);
v___x_1279_ = lean_box(0);
v_isShared_1280_ = v_isSharedCheck_1288_;
goto v_resetjp_1278_;
}
v_resetjp_1278_:
{
lean_object* v___x_1282_; 
if (v_isShared_1280_ == 0)
{
lean_ctor_set(v___x_1279_, 2, v___x_1271_);
v___x_1282_ = v___x_1279_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1287_; 
v_reuseFailAlloc_1287_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1287_, 0, v_caches_1273_);
lean_ctor_set(v_reuseFailAlloc_1287_, 1, v_typeAnalysis_1274_);
lean_ctor_set(v_reuseFailAlloc_1287_, 2, v___x_1271_);
lean_ctor_set(v_reuseFailAlloc_1287_, 3, v_hypotheses_1275_);
lean_ctor_set(v_reuseFailAlloc_1287_, 4, v_eprBvProblem_1277_);
lean_ctor_set_uint8(v_reuseFailAlloc_1287_, sizeof(void*)*5, v_didChange_1276_);
v___x_1282_ = v_reuseFailAlloc_1287_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
lean_object* v___x_1283_; lean_object* v___x_1285_; 
v___x_1283_ = lean_st_ref_put(v_a_1239_, v___x_1282_);
if (v_isShared_1268_ == 0)
{
lean_ctor_set(v___x_1267_, 0, v___x_1255_);
v___x_1285_ = v___x_1267_;
goto v_reusejp_1284_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v___x_1255_);
v___x_1285_ = v_reuseFailAlloc_1286_;
goto v_reusejp_1284_;
}
v_reusejp_1284_:
{
return v___x_1285_;
}
}
}
}
}
}
else
{
lean_object* v_a_1292_; lean_object* v___x_1294_; uint8_t v_isShared_1295_; uint8_t v_isSharedCheck_1299_; 
lean_del_object(v___x_1260_);
v_a_1292_ = lean_ctor_get(v___x_1264_, 0);
v_isSharedCheck_1299_ = !lean_is_exclusive(v___x_1264_);
if (v_isSharedCheck_1299_ == 0)
{
v___x_1294_ = v___x_1264_;
v_isShared_1295_ = v_isSharedCheck_1299_;
goto v_resetjp_1293_;
}
else
{
lean_inc(v_a_1292_);
lean_dec(v___x_1264_);
v___x_1294_ = lean_box(0);
v_isShared_1295_ = v_isSharedCheck_1299_;
goto v_resetjp_1293_;
}
v_resetjp_1293_:
{
lean_object* v___x_1297_; 
if (v_isShared_1295_ == 0)
{
v___x_1297_ = v___x_1294_;
goto v_reusejp_1296_;
}
else
{
lean_object* v_reuseFailAlloc_1298_; 
v_reuseFailAlloc_1298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1298_, 0, v_a_1292_);
v___x_1297_ = v_reuseFailAlloc_1298_;
goto v_reusejp_1296_;
}
v_reusejp_1296_:
{
return v___x_1297_;
}
}
}
}
}
else
{
lean_object* v___x_1302_; 
lean_dec_ref(v_target_1257_);
lean_dec_ref(v_falseProof_1238_);
if (v_isShared_1254_ == 0)
{
lean_ctor_set_tag(v___x_1253_, 0);
lean_ctor_set(v___x_1253_, 0, v___x_1255_);
v___x_1302_ = v___x_1253_;
goto v_reusejp_1301_;
}
else
{
lean_object* v_reuseFailAlloc_1303_; 
v_reuseFailAlloc_1303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1303_, 0, v___x_1255_);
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
else
{
lean_object* v_mvar_1306_; lean_object* v___x_1307_; 
v_mvar_1306_ = lean_ctor_get(v_target_1251_, 0);
lean_inc(v_mvar_1306_);
lean_dec_ref(v_target_1251_);
v___x_1307_ = l_Lean_MVarId_assignFalseProof(v_mvar_1306_, v_falseProof_1238_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_);
return v___x_1307_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg___boxed(lean_object* v_falseProof_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_){
_start:
{
lean_object* v_res_1320_; 
v_res_1320_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(v_falseProof_1308_, v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_, v_a_1317_, v_a_1318_);
lean_dec(v_a_1318_);
lean_dec_ref(v_a_1317_);
lean_dec(v_a_1316_);
lean_dec_ref(v_a_1315_);
lean_dec(v_a_1314_);
lean_dec_ref(v_a_1313_);
lean_dec(v_a_1312_);
lean_dec_ref(v_a_1311_);
lean_dec(v_a_1310_);
lean_dec(v_a_1309_);
return v_res_1320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget(lean_object* v_falseProof_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_){
_start:
{
lean_object* v___x_1334_; 
v___x_1334_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(v_falseProof_1321_, v_a_1323_, v_a_1324_, v_a_1325_, v_a_1326_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_);
return v___x_1334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___boxed(lean_object* v_falseProof_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_){
_start:
{
lean_object* v_res_1348_; 
v_res_1348_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget(v_falseProof_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_);
lean_dec(v_a_1346_);
lean_dec_ref(v_a_1345_);
lean_dec(v_a_1344_);
lean_dec_ref(v_a_1343_);
lean_dec(v_a_1342_);
lean_dec_ref(v_a_1341_);
lean_dec(v_a_1340_);
lean_dec_ref(v_a_1339_);
lean_dec(v_a_1338_);
lean_dec(v_a_1337_);
lean_dec_ref(v_a_1336_);
return v_res_1348_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange___redArg(lean_object* v_a_1349_){
_start:
{
lean_object* v___x_1351_; uint8_t v_didChange_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1351_ = lean_st_ref_get(v_a_1349_);
v_didChange_1352_ = lean_ctor_get_uint8(v___x_1351_, sizeof(void*)*5);
lean_dec(v___x_1351_);
v___x_1353_ = lean_box(v_didChange_1352_);
v___x_1354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1354_, 0, v___x_1353_);
return v___x_1354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange___redArg___boxed(lean_object* v_a_1355_, lean_object* v_a_1356_){
_start:
{
lean_object* v_res_1357_; 
v_res_1357_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange___redArg(v_a_1355_);
lean_dec(v_a_1355_);
return v_res_1357_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange(lean_object* v_a_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_, lean_object* v_a_1368_){
_start:
{
lean_object* v___x_1370_; uint8_t v_didChange_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1370_ = lean_st_ref_get(v_a_1359_);
v_didChange_1371_ = lean_ctor_get_uint8(v___x_1370_, sizeof(void*)*5);
lean_dec(v___x_1370_);
v___x_1372_ = lean_box(v_didChange_1371_);
v___x_1373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1373_, 0, v___x_1372_);
return v___x_1373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange___boxed(lean_object* v_a_1374_, lean_object* v_a_1375_, lean_object* v_a_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_, lean_object* v_a_1385_){
_start:
{
lean_object* v_res_1386_; 
v_res_1386_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_didChange(v_a_1374_, v_a_1375_, v_a_1376_, v_a_1377_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_, v_a_1384_);
lean_dec(v_a_1384_);
lean_dec_ref(v_a_1383_);
lean_dec(v_a_1382_);
lean_dec_ref(v_a_1381_);
lean_dec(v_a_1380_);
lean_dec_ref(v_a_1379_);
lean_dec(v_a_1378_);
lean_dec_ref(v_a_1377_);
lean_dec(v_a_1376_);
lean_dec(v_a_1375_);
lean_dec_ref(v_a_1374_);
return v_res_1386_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange___redArg(lean_object* v_a_1387_){
_start:
{
lean_object* v___x_1389_; lean_object* v_caches_1390_; lean_object* v_typeAnalysis_1391_; lean_object* v_target_1392_; lean_object* v_hypotheses_1393_; lean_object* v_eprBvProblem_1394_; lean_object* v___x_1396_; uint8_t v_isShared_1397_; uint8_t v_isSharedCheck_1405_; 
v___x_1389_ = lean_st_ref_take(v_a_1387_);
v_caches_1390_ = lean_ctor_get(v___x_1389_, 0);
v_typeAnalysis_1391_ = lean_ctor_get(v___x_1389_, 1);
v_target_1392_ = lean_ctor_get(v___x_1389_, 2);
v_hypotheses_1393_ = lean_ctor_get(v___x_1389_, 3);
v_eprBvProblem_1394_ = lean_ctor_get(v___x_1389_, 4);
v_isSharedCheck_1405_ = !lean_is_exclusive(v___x_1389_);
if (v_isSharedCheck_1405_ == 0)
{
v___x_1396_ = v___x_1389_;
v_isShared_1397_ = v_isSharedCheck_1405_;
goto v_resetjp_1395_;
}
else
{
lean_inc(v_eprBvProblem_1394_);
lean_inc(v_hypotheses_1393_);
lean_inc(v_target_1392_);
lean_inc(v_typeAnalysis_1391_);
lean_inc(v_caches_1390_);
lean_dec(v___x_1389_);
v___x_1396_ = lean_box(0);
v_isShared_1397_ = v_isSharedCheck_1405_;
goto v_resetjp_1395_;
}
v_resetjp_1395_:
{
lean_object* v___x_1398_; uint8_t v___x_1399_; lean_object* v___x_1401_; 
v___x_1398_ = lean_box(0);
v___x_1399_ = 0;
if (v_isShared_1397_ == 0)
{
v___x_1401_ = v___x_1396_;
goto v_reusejp_1400_;
}
else
{
lean_object* v_reuseFailAlloc_1404_; 
v_reuseFailAlloc_1404_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1404_, 0, v_caches_1390_);
lean_ctor_set(v_reuseFailAlloc_1404_, 1, v_typeAnalysis_1391_);
lean_ctor_set(v_reuseFailAlloc_1404_, 2, v_target_1392_);
lean_ctor_set(v_reuseFailAlloc_1404_, 3, v_hypotheses_1393_);
lean_ctor_set(v_reuseFailAlloc_1404_, 4, v_eprBvProblem_1394_);
v___x_1401_ = v_reuseFailAlloc_1404_;
goto v_reusejp_1400_;
}
v_reusejp_1400_:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; 
lean_ctor_set_uint8(v___x_1401_, sizeof(void*)*5, v___x_1399_);
v___x_1402_ = lean_st_ref_put(v_a_1387_, v___x_1401_);
v___x_1403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1403_, 0, v___x_1398_);
return v___x_1403_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange___redArg___boxed(lean_object* v_a_1406_, lean_object* v_a_1407_){
_start:
{
lean_object* v_res_1408_; 
v_res_1408_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange___redArg(v_a_1406_);
lean_dec(v_a_1406_);
return v_res_1408_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange(lean_object* v_a_1409_, lean_object* v_a_1410_, lean_object* v_a_1411_, lean_object* v_a_1412_, lean_object* v_a_1413_, lean_object* v_a_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_){
_start:
{
lean_object* v___x_1421_; lean_object* v_caches_1422_; lean_object* v_typeAnalysis_1423_; lean_object* v_target_1424_; lean_object* v_hypotheses_1425_; lean_object* v_eprBvProblem_1426_; lean_object* v___x_1428_; uint8_t v_isShared_1429_; uint8_t v_isSharedCheck_1437_; 
v___x_1421_ = lean_st_ref_take(v_a_1410_);
v_caches_1422_ = lean_ctor_get(v___x_1421_, 0);
v_typeAnalysis_1423_ = lean_ctor_get(v___x_1421_, 1);
v_target_1424_ = lean_ctor_get(v___x_1421_, 2);
v_hypotheses_1425_ = lean_ctor_get(v___x_1421_, 3);
v_eprBvProblem_1426_ = lean_ctor_get(v___x_1421_, 4);
v_isSharedCheck_1437_ = !lean_is_exclusive(v___x_1421_);
if (v_isSharedCheck_1437_ == 0)
{
v___x_1428_ = v___x_1421_;
v_isShared_1429_ = v_isSharedCheck_1437_;
goto v_resetjp_1427_;
}
else
{
lean_inc(v_eprBvProblem_1426_);
lean_inc(v_hypotheses_1425_);
lean_inc(v_target_1424_);
lean_inc(v_typeAnalysis_1423_);
lean_inc(v_caches_1422_);
lean_dec(v___x_1421_);
v___x_1428_ = lean_box(0);
v_isShared_1429_ = v_isSharedCheck_1437_;
goto v_resetjp_1427_;
}
v_resetjp_1427_:
{
lean_object* v___x_1430_; uint8_t v___x_1431_; lean_object* v___x_1433_; 
v___x_1430_ = lean_box(0);
v___x_1431_ = 0;
if (v_isShared_1429_ == 0)
{
v___x_1433_ = v___x_1428_;
goto v_reusejp_1432_;
}
else
{
lean_object* v_reuseFailAlloc_1436_; 
v_reuseFailAlloc_1436_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1436_, 0, v_caches_1422_);
lean_ctor_set(v_reuseFailAlloc_1436_, 1, v_typeAnalysis_1423_);
lean_ctor_set(v_reuseFailAlloc_1436_, 2, v_target_1424_);
lean_ctor_set(v_reuseFailAlloc_1436_, 3, v_hypotheses_1425_);
lean_ctor_set(v_reuseFailAlloc_1436_, 4, v_eprBvProblem_1426_);
v___x_1433_ = v_reuseFailAlloc_1436_;
goto v_reusejp_1432_;
}
v_reusejp_1432_:
{
lean_object* v___x_1434_; lean_object* v___x_1435_; 
lean_ctor_set_uint8(v___x_1433_, sizeof(void*)*5, v___x_1431_);
v___x_1434_ = lean_st_ref_put(v_a_1410_, v___x_1433_);
v___x_1435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1435_, 0, v___x_1430_);
return v___x_1435_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange___boxed(lean_object* v_a_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_, lean_object* v_a_1443_, lean_object* v_a_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_){
_start:
{
lean_object* v_res_1450_; 
v_res_1450_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_resetDidChange(v_a_1438_, v_a_1439_, v_a_1440_, v_a_1441_, v_a_1442_, v_a_1443_, v_a_1444_, v_a_1445_, v_a_1446_, v_a_1447_, v_a_1448_);
lean_dec(v_a_1448_);
lean_dec_ref(v_a_1447_);
lean_dec(v_a_1446_);
lean_dec_ref(v_a_1445_);
lean_dec(v_a_1444_);
lean_dec_ref(v_a_1443_);
lean_dec(v_a_1442_);
lean_dec_ref(v_a_1441_);
lean_dec(v_a_1440_);
lean_dec(v_a_1439_);
lean_dec_ref(v_a_1438_);
return v_res_1450_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange___redArg(lean_object* v_a_1451_){
_start:
{
lean_object* v___x_1453_; lean_object* v_caches_1454_; lean_object* v_typeAnalysis_1455_; lean_object* v_target_1456_; lean_object* v_hypotheses_1457_; lean_object* v_eprBvProblem_1458_; lean_object* v___x_1460_; uint8_t v_isShared_1461_; uint8_t v_isSharedCheck_1469_; 
v___x_1453_ = lean_st_ref_take(v_a_1451_);
v_caches_1454_ = lean_ctor_get(v___x_1453_, 0);
v_typeAnalysis_1455_ = lean_ctor_get(v___x_1453_, 1);
v_target_1456_ = lean_ctor_get(v___x_1453_, 2);
v_hypotheses_1457_ = lean_ctor_get(v___x_1453_, 3);
v_eprBvProblem_1458_ = lean_ctor_get(v___x_1453_, 4);
v_isSharedCheck_1469_ = !lean_is_exclusive(v___x_1453_);
if (v_isSharedCheck_1469_ == 0)
{
v___x_1460_ = v___x_1453_;
v_isShared_1461_ = v_isSharedCheck_1469_;
goto v_resetjp_1459_;
}
else
{
lean_inc(v_eprBvProblem_1458_);
lean_inc(v_hypotheses_1457_);
lean_inc(v_target_1456_);
lean_inc(v_typeAnalysis_1455_);
lean_inc(v_caches_1454_);
lean_dec(v___x_1453_);
v___x_1460_ = lean_box(0);
v_isShared_1461_ = v_isSharedCheck_1469_;
goto v_resetjp_1459_;
}
v_resetjp_1459_:
{
lean_object* v___x_1462_; uint8_t v___x_1463_; lean_object* v___x_1465_; 
v___x_1462_ = lean_box(0);
v___x_1463_ = 1;
if (v_isShared_1461_ == 0)
{
v___x_1465_ = v___x_1460_;
goto v_reusejp_1464_;
}
else
{
lean_object* v_reuseFailAlloc_1468_; 
v_reuseFailAlloc_1468_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1468_, 0, v_caches_1454_);
lean_ctor_set(v_reuseFailAlloc_1468_, 1, v_typeAnalysis_1455_);
lean_ctor_set(v_reuseFailAlloc_1468_, 2, v_target_1456_);
lean_ctor_set(v_reuseFailAlloc_1468_, 3, v_hypotheses_1457_);
lean_ctor_set(v_reuseFailAlloc_1468_, 4, v_eprBvProblem_1458_);
v___x_1465_ = v_reuseFailAlloc_1468_;
goto v_reusejp_1464_;
}
v_reusejp_1464_:
{
lean_object* v___x_1466_; lean_object* v___x_1467_; 
lean_ctor_set_uint8(v___x_1465_, sizeof(void*)*5, v___x_1463_);
v___x_1466_ = lean_st_ref_put(v_a_1451_, v___x_1465_);
v___x_1467_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1462_);
return v___x_1467_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange___redArg___boxed(lean_object* v_a_1470_, lean_object* v_a_1471_){
_start:
{
lean_object* v_res_1472_; 
v_res_1472_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange___redArg(v_a_1470_);
lean_dec(v_a_1470_);
return v_res_1472_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange(lean_object* v_a_1473_, lean_object* v_a_1474_, lean_object* v_a_1475_, lean_object* v_a_1476_, lean_object* v_a_1477_, lean_object* v_a_1478_, lean_object* v_a_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_){
_start:
{
lean_object* v___x_1485_; lean_object* v_caches_1486_; lean_object* v_typeAnalysis_1487_; lean_object* v_target_1488_; lean_object* v_hypotheses_1489_; lean_object* v_eprBvProblem_1490_; lean_object* v___x_1492_; uint8_t v_isShared_1493_; uint8_t v_isSharedCheck_1501_; 
v___x_1485_ = lean_st_ref_take(v_a_1474_);
v_caches_1486_ = lean_ctor_get(v___x_1485_, 0);
v_typeAnalysis_1487_ = lean_ctor_get(v___x_1485_, 1);
v_target_1488_ = lean_ctor_get(v___x_1485_, 2);
v_hypotheses_1489_ = lean_ctor_get(v___x_1485_, 3);
v_eprBvProblem_1490_ = lean_ctor_get(v___x_1485_, 4);
v_isSharedCheck_1501_ = !lean_is_exclusive(v___x_1485_);
if (v_isSharedCheck_1501_ == 0)
{
v___x_1492_ = v___x_1485_;
v_isShared_1493_ = v_isSharedCheck_1501_;
goto v_resetjp_1491_;
}
else
{
lean_inc(v_eprBvProblem_1490_);
lean_inc(v_hypotheses_1489_);
lean_inc(v_target_1488_);
lean_inc(v_typeAnalysis_1487_);
lean_inc(v_caches_1486_);
lean_dec(v___x_1485_);
v___x_1492_ = lean_box(0);
v_isShared_1493_ = v_isSharedCheck_1501_;
goto v_resetjp_1491_;
}
v_resetjp_1491_:
{
lean_object* v___x_1494_; uint8_t v___x_1495_; lean_object* v___x_1497_; 
v___x_1494_ = lean_box(0);
v___x_1495_ = 1;
if (v_isShared_1493_ == 0)
{
v___x_1497_ = v___x_1492_;
goto v_reusejp_1496_;
}
else
{
lean_object* v_reuseFailAlloc_1500_; 
v_reuseFailAlloc_1500_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1500_, 0, v_caches_1486_);
lean_ctor_set(v_reuseFailAlloc_1500_, 1, v_typeAnalysis_1487_);
lean_ctor_set(v_reuseFailAlloc_1500_, 2, v_target_1488_);
lean_ctor_set(v_reuseFailAlloc_1500_, 3, v_hypotheses_1489_);
lean_ctor_set(v_reuseFailAlloc_1500_, 4, v_eprBvProblem_1490_);
v___x_1497_ = v_reuseFailAlloc_1500_;
goto v_reusejp_1496_;
}
v_reusejp_1496_:
{
lean_object* v___x_1498_; lean_object* v___x_1499_; 
lean_ctor_set_uint8(v___x_1497_, sizeof(void*)*5, v___x_1495_);
v___x_1498_ = lean_st_ref_put(v_a_1474_, v___x_1497_);
v___x_1499_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1499_, 0, v___x_1494_);
return v___x_1499_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange___boxed(lean_object* v_a_1502_, lean_object* v_a_1503_, lean_object* v_a_1504_, lean_object* v_a_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_){
_start:
{
lean_object* v_res_1514_; 
v_res_1514_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange(v_a_1502_, v_a_1503_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_, v_a_1509_, v_a_1510_, v_a_1511_, v_a_1512_);
lean_dec(v_a_1512_);
lean_dec_ref(v_a_1511_);
lean_dec(v_a_1510_);
lean_dec_ref(v_a_1509_);
lean_dec(v_a_1508_);
lean_dec_ref(v_a_1507_);
lean_dec(v_a_1506_);
lean_dec_ref(v_a_1505_);
lean_dec(v_a_1504_);
lean_dec(v_a_1503_);
lean_dec_ref(v_a_1502_);
return v_res_1514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches___redArg(lean_object* v_a_1515_){
_start:
{
lean_object* v___x_1517_; lean_object* v_caches_1518_; lean_object* v___x_1519_; 
v___x_1517_ = lean_st_ref_get(v_a_1515_);
v_caches_1518_ = lean_ctor_get(v___x_1517_, 0);
lean_inc_ref(v_caches_1518_);
lean_dec(v___x_1517_);
v___x_1519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1519_, 0, v_caches_1518_);
return v___x_1519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches___redArg___boxed(lean_object* v_a_1520_, lean_object* v_a_1521_){
_start:
{
lean_object* v_res_1522_; 
v_res_1522_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches___redArg(v_a_1520_);
lean_dec(v_a_1520_);
return v_res_1522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches(lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_){
_start:
{
lean_object* v___x_1535_; lean_object* v_caches_1536_; lean_object* v___x_1537_; 
v___x_1535_ = lean_st_ref_get(v_a_1524_);
v_caches_1536_ = lean_ctor_get(v___x_1535_, 0);
lean_inc_ref(v_caches_1536_);
lean_dec(v___x_1535_);
v___x_1537_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1537_, 0, v_caches_1536_);
return v___x_1537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches___boxed(lean_object* v_a_1538_, lean_object* v_a_1539_, lean_object* v_a_1540_, lean_object* v_a_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_, lean_object* v_a_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_, lean_object* v_a_1548_, lean_object* v_a_1549_){
_start:
{
lean_object* v_res_1550_; 
v_res_1550_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getCaches(v_a_1538_, v_a_1539_, v_a_1540_, v_a_1541_, v_a_1542_, v_a_1543_, v_a_1544_, v_a_1545_, v_a_1546_, v_a_1547_, v_a_1548_);
lean_dec(v_a_1548_);
lean_dec_ref(v_a_1547_);
lean_dec(v_a_1546_);
lean_dec_ref(v_a_1545_);
lean_dec(v_a_1544_);
lean_dec_ref(v_a_1543_);
lean_dec(v_a_1542_);
lean_dec_ref(v_a_1541_);
lean_dec(v_a_1540_);
lean_dec(v_a_1539_);
lean_dec_ref(v_a_1538_);
return v_res_1550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches___redArg(lean_object* v_caches_1551_, lean_object* v_a_1552_){
_start:
{
lean_object* v___x_1554_; lean_object* v_typeAnalysis_1555_; lean_object* v_target_1556_; lean_object* v_hypotheses_1557_; uint8_t v_didChange_1558_; lean_object* v_eprBvProblem_1559_; lean_object* v___x_1561_; uint8_t v_isShared_1562_; uint8_t v_isSharedCheck_1569_; 
v___x_1554_ = lean_st_ref_take(v_a_1552_);
v_typeAnalysis_1555_ = lean_ctor_get(v___x_1554_, 1);
v_target_1556_ = lean_ctor_get(v___x_1554_, 2);
v_hypotheses_1557_ = lean_ctor_get(v___x_1554_, 3);
v_didChange_1558_ = lean_ctor_get_uint8(v___x_1554_, sizeof(void*)*5);
v_eprBvProblem_1559_ = lean_ctor_get(v___x_1554_, 4);
v_isSharedCheck_1569_ = !lean_is_exclusive(v___x_1554_);
if (v_isSharedCheck_1569_ == 0)
{
lean_object* v_unused_1570_; 
v_unused_1570_ = lean_ctor_get(v___x_1554_, 0);
lean_dec(v_unused_1570_);
v___x_1561_ = v___x_1554_;
v_isShared_1562_ = v_isSharedCheck_1569_;
goto v_resetjp_1560_;
}
else
{
lean_inc(v_eprBvProblem_1559_);
lean_inc(v_hypotheses_1557_);
lean_inc(v_target_1556_);
lean_inc(v_typeAnalysis_1555_);
lean_dec(v___x_1554_);
v___x_1561_ = lean_box(0);
v_isShared_1562_ = v_isSharedCheck_1569_;
goto v_resetjp_1560_;
}
v_resetjp_1560_:
{
lean_object* v___x_1563_; lean_object* v___x_1565_; 
v___x_1563_ = lean_box(0);
if (v_isShared_1562_ == 0)
{
lean_ctor_set(v___x_1561_, 0, v_caches_1551_);
v___x_1565_ = v___x_1561_;
goto v_reusejp_1564_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v_caches_1551_);
lean_ctor_set(v_reuseFailAlloc_1568_, 1, v_typeAnalysis_1555_);
lean_ctor_set(v_reuseFailAlloc_1568_, 2, v_target_1556_);
lean_ctor_set(v_reuseFailAlloc_1568_, 3, v_hypotheses_1557_);
lean_ctor_set(v_reuseFailAlloc_1568_, 4, v_eprBvProblem_1559_);
lean_ctor_set_uint8(v_reuseFailAlloc_1568_, sizeof(void*)*5, v_didChange_1558_);
v___x_1565_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1564_;
}
v_reusejp_1564_:
{
lean_object* v___x_1566_; lean_object* v___x_1567_; 
v___x_1566_ = lean_st_ref_put(v_a_1552_, v___x_1565_);
v___x_1567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1567_, 0, v___x_1563_);
return v___x_1567_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches___redArg___boxed(lean_object* v_caches_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_){
_start:
{
lean_object* v_res_1574_; 
v_res_1574_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches___redArg(v_caches_1571_, v_a_1572_);
lean_dec(v_a_1572_);
return v_res_1574_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches(lean_object* v_caches_1575_, lean_object* v_a_1576_, lean_object* v_a_1577_, lean_object* v_a_1578_, lean_object* v_a_1579_, lean_object* v_a_1580_, lean_object* v_a_1581_, lean_object* v_a_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_, lean_object* v_a_1586_){
_start:
{
lean_object* v___x_1588_; lean_object* v_typeAnalysis_1589_; lean_object* v_target_1590_; lean_object* v_hypotheses_1591_; uint8_t v_didChange_1592_; lean_object* v_eprBvProblem_1593_; lean_object* v___x_1595_; uint8_t v_isShared_1596_; uint8_t v_isSharedCheck_1603_; 
v___x_1588_ = lean_st_ref_take(v_a_1577_);
v_typeAnalysis_1589_ = lean_ctor_get(v___x_1588_, 1);
v_target_1590_ = lean_ctor_get(v___x_1588_, 2);
v_hypotheses_1591_ = lean_ctor_get(v___x_1588_, 3);
v_didChange_1592_ = lean_ctor_get_uint8(v___x_1588_, sizeof(void*)*5);
v_eprBvProblem_1593_ = lean_ctor_get(v___x_1588_, 4);
v_isSharedCheck_1603_ = !lean_is_exclusive(v___x_1588_);
if (v_isSharedCheck_1603_ == 0)
{
lean_object* v_unused_1604_; 
v_unused_1604_ = lean_ctor_get(v___x_1588_, 0);
lean_dec(v_unused_1604_);
v___x_1595_ = v___x_1588_;
v_isShared_1596_ = v_isSharedCheck_1603_;
goto v_resetjp_1594_;
}
else
{
lean_inc(v_eprBvProblem_1593_);
lean_inc(v_hypotheses_1591_);
lean_inc(v_target_1590_);
lean_inc(v_typeAnalysis_1589_);
lean_dec(v___x_1588_);
v___x_1595_ = lean_box(0);
v_isShared_1596_ = v_isSharedCheck_1603_;
goto v_resetjp_1594_;
}
v_resetjp_1594_:
{
lean_object* v___x_1597_; lean_object* v___x_1599_; 
v___x_1597_ = lean_box(0);
if (v_isShared_1596_ == 0)
{
lean_ctor_set(v___x_1595_, 0, v_caches_1575_);
v___x_1599_ = v___x_1595_;
goto v_reusejp_1598_;
}
else
{
lean_object* v_reuseFailAlloc_1602_; 
v_reuseFailAlloc_1602_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1602_, 0, v_caches_1575_);
lean_ctor_set(v_reuseFailAlloc_1602_, 1, v_typeAnalysis_1589_);
lean_ctor_set(v_reuseFailAlloc_1602_, 2, v_target_1590_);
lean_ctor_set(v_reuseFailAlloc_1602_, 3, v_hypotheses_1591_);
lean_ctor_set(v_reuseFailAlloc_1602_, 4, v_eprBvProblem_1593_);
lean_ctor_set_uint8(v_reuseFailAlloc_1602_, sizeof(void*)*5, v_didChange_1592_);
v___x_1599_ = v_reuseFailAlloc_1602_;
goto v_reusejp_1598_;
}
v_reusejp_1598_:
{
lean_object* v___x_1600_; lean_object* v___x_1601_; 
v___x_1600_ = lean_st_ref_put(v_a_1577_, v___x_1599_);
v___x_1601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1601_, 0, v___x_1597_);
return v___x_1601_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches___boxed(lean_object* v_caches_1605_, lean_object* v_a_1606_, lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_){
_start:
{
lean_object* v_res_1618_; 
v_res_1618_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setCaches(v_caches_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_, v_a_1615_, v_a_1616_);
lean_dec(v_a_1616_);
lean_dec_ref(v_a_1615_);
lean_dec(v_a_1614_);
lean_dec_ref(v_a_1613_);
lean_dec(v_a_1612_);
lean_dec_ref(v_a_1611_);
lean_dec(v_a_1610_);
lean_dec_ref(v_a_1609_);
lean_dec(v_a_1608_);
lean_dec(v_a_1607_);
lean_dec_ref(v_a_1606_);
return v_res_1618_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0(void){
_start:
{
lean_object* v___x_1619_; 
v___x_1619_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1619_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1(void){
_start:
{
lean_object* v___x_1620_; lean_object* v___x_1621_; 
v___x_1620_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0);
v___x_1621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1621_, 0, v___x_1620_);
return v___x_1621_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2(void){
_start:
{
lean_object* v___x_1622_; lean_object* v___x_1623_; 
v___x_1622_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1);
v___x_1623_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1623_, 0, v___x_1622_);
lean_ctor_set(v___x_1623_, 1, v___x_1622_);
lean_ctor_set(v___x_1623_, 2, v___x_1622_);
lean_ctor_set(v___x_1623_, 3, v___x_1622_);
return v___x_1623_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg(lean_object* v_a_1624_, lean_object* v_a_1625_){
_start:
{
uint8_t v_keepCaches_1627_; 
v_keepCaches_1627_ = lean_ctor_get_uint8(v_a_1624_, sizeof(void*)*2);
if (v_keepCaches_1627_ == 0)
{
lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v_typeAnalysis_1630_; lean_object* v_target_1631_; lean_object* v_hypotheses_1632_; uint8_t v_didChange_1633_; lean_object* v_eprBvProblem_1634_; lean_object* v___x_1636_; uint8_t v_isShared_1637_; uint8_t v_isSharedCheck_1644_; 
v___x_1628_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2);
v___x_1629_ = lean_st_ref_take(v_a_1625_);
v_typeAnalysis_1630_ = lean_ctor_get(v___x_1629_, 1);
v_target_1631_ = lean_ctor_get(v___x_1629_, 2);
v_hypotheses_1632_ = lean_ctor_get(v___x_1629_, 3);
v_didChange_1633_ = lean_ctor_get_uint8(v___x_1629_, sizeof(void*)*5);
v_eprBvProblem_1634_ = lean_ctor_get(v___x_1629_, 4);
v_isSharedCheck_1644_ = !lean_is_exclusive(v___x_1629_);
if (v_isSharedCheck_1644_ == 0)
{
lean_object* v_unused_1645_; 
v_unused_1645_ = lean_ctor_get(v___x_1629_, 0);
lean_dec(v_unused_1645_);
v___x_1636_ = v___x_1629_;
v_isShared_1637_ = v_isSharedCheck_1644_;
goto v_resetjp_1635_;
}
else
{
lean_inc(v_eprBvProblem_1634_);
lean_inc(v_hypotheses_1632_);
lean_inc(v_target_1631_);
lean_inc(v_typeAnalysis_1630_);
lean_dec(v___x_1629_);
v___x_1636_ = lean_box(0);
v_isShared_1637_ = v_isSharedCheck_1644_;
goto v_resetjp_1635_;
}
v_resetjp_1635_:
{
lean_object* v___x_1638_; lean_object* v___x_1640_; 
v___x_1638_ = lean_box(0);
if (v_isShared_1637_ == 0)
{
lean_ctor_set(v___x_1636_, 0, v___x_1628_);
v___x_1640_ = v___x_1636_;
goto v_reusejp_1639_;
}
else
{
lean_object* v_reuseFailAlloc_1643_; 
v_reuseFailAlloc_1643_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1643_, 0, v___x_1628_);
lean_ctor_set(v_reuseFailAlloc_1643_, 1, v_typeAnalysis_1630_);
lean_ctor_set(v_reuseFailAlloc_1643_, 2, v_target_1631_);
lean_ctor_set(v_reuseFailAlloc_1643_, 3, v_hypotheses_1632_);
lean_ctor_set(v_reuseFailAlloc_1643_, 4, v_eprBvProblem_1634_);
lean_ctor_set_uint8(v_reuseFailAlloc_1643_, sizeof(void*)*5, v_didChange_1633_);
v___x_1640_ = v_reuseFailAlloc_1643_;
goto v_reusejp_1639_;
}
v_reusejp_1639_:
{
lean_object* v___x_1641_; lean_object* v___x_1642_; 
v___x_1641_ = lean_st_ref_put(v_a_1625_, v___x_1640_);
v___x_1642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1642_, 0, v___x_1638_);
return v___x_1642_;
}
}
}
else
{
lean_object* v___x_1646_; lean_object* v___x_1647_; 
v___x_1646_ = lean_box(0);
v___x_1647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1647_, 0, v___x_1646_);
return v___x_1647_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___boxed(lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_){
_start:
{
lean_object* v_res_1651_; 
v_res_1651_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg(v_a_1648_, v_a_1649_);
lean_dec(v_a_1649_);
lean_dec_ref(v_a_1648_);
return v_res_1651_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches(lean_object* v_a_1652_, lean_object* v_a_1653_, lean_object* v_a_1654_, lean_object* v_a_1655_, lean_object* v_a_1656_, lean_object* v_a_1657_, lean_object* v_a_1658_, lean_object* v_a_1659_, lean_object* v_a_1660_, lean_object* v_a_1661_, lean_object* v_a_1662_){
_start:
{
lean_object* v___x_1664_; 
v___x_1664_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg(v_a_1652_, v_a_1653_);
return v___x_1664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___boxed(lean_object* v_a_1665_, lean_object* v_a_1666_, lean_object* v_a_1667_, lean_object* v_a_1668_, lean_object* v_a_1669_, lean_object* v_a_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_, lean_object* v_a_1676_){
_start:
{
lean_object* v_res_1677_; 
v_res_1677_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches(v_a_1665_, v_a_1666_, v_a_1667_, v_a_1668_, v_a_1669_, v_a_1670_, v_a_1671_, v_a_1672_, v_a_1673_, v_a_1674_, v_a_1675_);
lean_dec(v_a_1675_);
lean_dec_ref(v_a_1674_);
lean_dec(v_a_1673_);
lean_dec_ref(v_a_1672_);
lean_dec(v_a_1671_);
lean_dec_ref(v_a_1670_);
lean_dec(v_a_1669_);
lean_dec_ref(v_a_1668_);
lean_dec(v_a_1667_);
lean_dec(v_a_1666_);
lean_dec_ref(v_a_1665_);
return v_res_1677_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis___redArg(lean_object* v_a_1678_){
_start:
{
lean_object* v___x_1680_; lean_object* v_typeAnalysis_1681_; lean_object* v___x_1682_; 
v___x_1680_ = lean_st_ref_get(v_a_1678_);
v_typeAnalysis_1681_ = lean_ctor_get(v___x_1680_, 1);
lean_inc_ref(v_typeAnalysis_1681_);
lean_dec(v___x_1680_);
v___x_1682_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1682_, 0, v_typeAnalysis_1681_);
return v___x_1682_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis___redArg___boxed(lean_object* v_a_1683_, lean_object* v_a_1684_){
_start:
{
lean_object* v_res_1685_; 
v_res_1685_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis___redArg(v_a_1683_);
lean_dec(v_a_1683_);
return v_res_1685_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis(lean_object* v_a_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_, lean_object* v_a_1692_, lean_object* v_a_1693_, lean_object* v_a_1694_, lean_object* v_a_1695_, lean_object* v_a_1696_){
_start:
{
lean_object* v___x_1698_; lean_object* v_typeAnalysis_1699_; lean_object* v___x_1700_; 
v___x_1698_ = lean_st_ref_get(v_a_1687_);
v_typeAnalysis_1699_ = lean_ctor_get(v___x_1698_, 1);
lean_inc_ref(v_typeAnalysis_1699_);
lean_dec(v___x_1698_);
v___x_1700_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1700_, 0, v_typeAnalysis_1699_);
return v___x_1700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis___boxed(lean_object* v_a_1701_, lean_object* v_a_1702_, lean_object* v_a_1703_, lean_object* v_a_1704_, lean_object* v_a_1705_, lean_object* v_a_1706_, lean_object* v_a_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_, lean_object* v_a_1711_, lean_object* v_a_1712_){
_start:
{
lean_object* v_res_1713_; 
v_res_1713_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getTypeAnalysis(v_a_1701_, v_a_1702_, v_a_1703_, v_a_1704_, v_a_1705_, v_a_1706_, v_a_1707_, v_a_1708_, v_a_1709_, v_a_1710_, v_a_1711_);
lean_dec(v_a_1711_);
lean_dec_ref(v_a_1710_);
lean_dec(v_a_1709_);
lean_dec_ref(v_a_1708_);
lean_dec(v_a_1707_);
lean_dec_ref(v_a_1706_);
lean_dec(v_a_1705_);
lean_dec_ref(v_a_1704_);
lean_dec(v_a_1703_);
lean_dec(v_a_1702_);
lean_dec_ref(v_a_1701_);
return v_res_1713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg(lean_object* v_n_1719_, lean_object* v_a_1720_){
_start:
{
lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v_typeAnalysis_1725_; lean_object* v_interestingStructures_1726_; lean_object* v_uninteresting_1727_; uint8_t v___x_1728_; 
v___x_1722_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_1723_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_1724_ = lean_st_ref_get(v_a_1720_);
v_typeAnalysis_1725_ = lean_ctor_get(v___x_1724_, 1);
lean_inc_ref(v_typeAnalysis_1725_);
lean_dec(v___x_1724_);
v_interestingStructures_1726_ = lean_ctor_get(v_typeAnalysis_1725_, 0);
lean_inc_ref(v_interestingStructures_1726_);
v_uninteresting_1727_ = lean_ctor_get(v_typeAnalysis_1725_, 3);
lean_inc_ref(v_uninteresting_1727_);
lean_dec_ref(v_typeAnalysis_1725_);
lean_inc(v_n_1719_);
v___x_1728_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1722_, v___x_1723_, v_uninteresting_1727_, v_n_1719_);
lean_dec_ref(v_uninteresting_1727_);
if (v___x_1728_ == 0)
{
uint8_t v___x_1729_; 
v___x_1729_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1722_, v___x_1723_, v_interestingStructures_1726_, v_n_1719_);
lean_dec_ref(v_interestingStructures_1726_);
if (v___x_1729_ == 0)
{
lean_object* v___x_1730_; lean_object* v___x_1731_; 
v___x_1730_ = lean_box(0);
v___x_1731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1731_, 0, v___x_1730_);
return v___x_1731_;
}
else
{
lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; 
v___x_1732_ = lean_box(v___x_1729_);
v___x_1733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1733_, 0, v___x_1732_);
v___x_1734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1734_, 0, v___x_1733_);
return v___x_1734_;
}
}
else
{
lean_object* v___x_1735_; lean_object* v___x_1736_; 
lean_dec_ref(v_interestingStructures_1726_);
lean_dec(v_n_1719_);
v___x_1735_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__2));
v___x_1736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1736_, 0, v___x_1735_);
return v___x_1736_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___boxed(lean_object* v_n_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_){
_start:
{
lean_object* v_res_1740_; 
v_res_1740_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg(v_n_1737_, v_a_1738_);
lean_dec(v_a_1738_);
return v_res_1740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure(lean_object* v_n_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_, lean_object* v_a_1745_, lean_object* v_a_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_){
_start:
{
lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v_typeAnalysis_1757_; lean_object* v_interestingStructures_1758_; lean_object* v_uninteresting_1759_; uint8_t v___x_1760_; 
v___x_1754_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_1755_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_1756_ = lean_st_ref_get(v_a_1743_);
v_typeAnalysis_1757_ = lean_ctor_get(v___x_1756_, 1);
lean_inc_ref(v_typeAnalysis_1757_);
lean_dec(v___x_1756_);
v_interestingStructures_1758_ = lean_ctor_get(v_typeAnalysis_1757_, 0);
lean_inc_ref(v_interestingStructures_1758_);
v_uninteresting_1759_ = lean_ctor_get(v_typeAnalysis_1757_, 3);
lean_inc_ref(v_uninteresting_1759_);
lean_dec_ref(v_typeAnalysis_1757_);
lean_inc(v_n_1741_);
v___x_1760_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1754_, v___x_1755_, v_uninteresting_1759_, v_n_1741_);
lean_dec_ref(v_uninteresting_1759_);
if (v___x_1760_ == 0)
{
uint8_t v___x_1761_; 
v___x_1761_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___x_1754_, v___x_1755_, v_interestingStructures_1758_, v_n_1741_);
lean_dec_ref(v_interestingStructures_1758_);
if (v___x_1761_ == 0)
{
lean_object* v___x_1762_; lean_object* v___x_1763_; 
v___x_1762_ = lean_box(0);
v___x_1763_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1763_, 0, v___x_1762_);
return v___x_1763_;
}
else
{
lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; 
v___x_1764_ = lean_box(v___x_1761_);
v___x_1765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1765_, 0, v___x_1764_);
v___x_1766_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1766_, 0, v___x_1765_);
return v___x_1766_;
}
}
else
{
lean_object* v___x_1767_; lean_object* v___x_1768_; 
lean_dec_ref(v_interestingStructures_1758_);
lean_dec(v_n_1741_);
v___x_1767_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__2));
v___x_1768_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1768_, 0, v___x_1767_);
return v___x_1768_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___boxed(lean_object* v_n_1769_, lean_object* v_a_1770_, lean_object* v_a_1771_, lean_object* v_a_1772_, lean_object* v_a_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_, lean_object* v_a_1776_, lean_object* v_a_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_, lean_object* v_a_1780_, lean_object* v_a_1781_){
_start:
{
lean_object* v_res_1782_; 
v_res_1782_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure(v_n_1769_, v_a_1770_, v_a_1771_, v_a_1772_, v_a_1773_, v_a_1774_, v_a_1775_, v_a_1776_, v_a_1777_, v_a_1778_, v_a_1779_, v_a_1780_);
lean_dec(v_a_1780_);
lean_dec_ref(v_a_1779_);
lean_dec(v_a_1778_);
lean_dec_ref(v_a_1777_);
lean_dec(v_a_1776_);
lean_dec_ref(v_a_1775_);
lean_dec(v_a_1774_);
lean_dec_ref(v_a_1773_);
lean_dec(v_a_1772_);
lean_dec(v_a_1771_);
lean_dec_ref(v_a_1770_);
return v_res_1782_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis___redArg(lean_object* v_f_1783_, lean_object* v_a_1784_){
_start:
{
lean_object* v___x_1786_; lean_object* v_caches_1787_; lean_object* v_typeAnalysis_1788_; lean_object* v_target_1789_; lean_object* v_hypotheses_1790_; uint8_t v_didChange_1791_; lean_object* v_eprBvProblem_1792_; lean_object* v___x_1794_; uint8_t v_isShared_1795_; uint8_t v_isSharedCheck_1803_; 
v___x_1786_ = lean_st_ref_take(v_a_1784_);
v_caches_1787_ = lean_ctor_get(v___x_1786_, 0);
v_typeAnalysis_1788_ = lean_ctor_get(v___x_1786_, 1);
v_target_1789_ = lean_ctor_get(v___x_1786_, 2);
v_hypotheses_1790_ = lean_ctor_get(v___x_1786_, 3);
v_didChange_1791_ = lean_ctor_get_uint8(v___x_1786_, sizeof(void*)*5);
v_eprBvProblem_1792_ = lean_ctor_get(v___x_1786_, 4);
v_isSharedCheck_1803_ = !lean_is_exclusive(v___x_1786_);
if (v_isSharedCheck_1803_ == 0)
{
v___x_1794_ = v___x_1786_;
v_isShared_1795_ = v_isSharedCheck_1803_;
goto v_resetjp_1793_;
}
else
{
lean_inc(v_eprBvProblem_1792_);
lean_inc(v_hypotheses_1790_);
lean_inc(v_target_1789_);
lean_inc(v_typeAnalysis_1788_);
lean_inc(v_caches_1787_);
lean_dec(v___x_1786_);
v___x_1794_ = lean_box(0);
v_isShared_1795_ = v_isSharedCheck_1803_;
goto v_resetjp_1793_;
}
v_resetjp_1793_:
{
lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1799_; 
v___x_1796_ = lean_box(0);
v___x_1797_ = lean_apply_1(v_f_1783_, v_typeAnalysis_1788_);
if (v_isShared_1795_ == 0)
{
lean_ctor_set(v___x_1794_, 1, v___x_1797_);
v___x_1799_ = v___x_1794_;
goto v_reusejp_1798_;
}
else
{
lean_object* v_reuseFailAlloc_1802_; 
v_reuseFailAlloc_1802_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1802_, 0, v_caches_1787_);
lean_ctor_set(v_reuseFailAlloc_1802_, 1, v___x_1797_);
lean_ctor_set(v_reuseFailAlloc_1802_, 2, v_target_1789_);
lean_ctor_set(v_reuseFailAlloc_1802_, 3, v_hypotheses_1790_);
lean_ctor_set(v_reuseFailAlloc_1802_, 4, v_eprBvProblem_1792_);
lean_ctor_set_uint8(v_reuseFailAlloc_1802_, sizeof(void*)*5, v_didChange_1791_);
v___x_1799_ = v_reuseFailAlloc_1802_;
goto v_reusejp_1798_;
}
v_reusejp_1798_:
{
lean_object* v___x_1800_; lean_object* v___x_1801_; 
v___x_1800_ = lean_st_ref_put(v_a_1784_, v___x_1799_);
v___x_1801_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1801_, 0, v___x_1796_);
return v___x_1801_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis___redArg___boxed(lean_object* v_f_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_){
_start:
{
lean_object* v_res_1807_; 
v_res_1807_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis___redArg(v_f_1804_, v_a_1805_);
lean_dec(v_a_1805_);
return v_res_1807_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis(lean_object* v_f_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_, lean_object* v_a_1811_, lean_object* v_a_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_){
_start:
{
lean_object* v___x_1821_; lean_object* v_caches_1822_; lean_object* v_typeAnalysis_1823_; lean_object* v_target_1824_; lean_object* v_hypotheses_1825_; uint8_t v_didChange_1826_; lean_object* v_eprBvProblem_1827_; lean_object* v___x_1829_; uint8_t v_isShared_1830_; uint8_t v_isSharedCheck_1838_; 
v___x_1821_ = lean_st_ref_take(v_a_1810_);
v_caches_1822_ = lean_ctor_get(v___x_1821_, 0);
v_typeAnalysis_1823_ = lean_ctor_get(v___x_1821_, 1);
v_target_1824_ = lean_ctor_get(v___x_1821_, 2);
v_hypotheses_1825_ = lean_ctor_get(v___x_1821_, 3);
v_didChange_1826_ = lean_ctor_get_uint8(v___x_1821_, sizeof(void*)*5);
v_eprBvProblem_1827_ = lean_ctor_get(v___x_1821_, 4);
v_isSharedCheck_1838_ = !lean_is_exclusive(v___x_1821_);
if (v_isSharedCheck_1838_ == 0)
{
v___x_1829_ = v___x_1821_;
v_isShared_1830_ = v_isSharedCheck_1838_;
goto v_resetjp_1828_;
}
else
{
lean_inc(v_eprBvProblem_1827_);
lean_inc(v_hypotheses_1825_);
lean_inc(v_target_1824_);
lean_inc(v_typeAnalysis_1823_);
lean_inc(v_caches_1822_);
lean_dec(v___x_1821_);
v___x_1829_ = lean_box(0);
v_isShared_1830_ = v_isSharedCheck_1838_;
goto v_resetjp_1828_;
}
v_resetjp_1828_:
{
lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1834_; 
v___x_1831_ = lean_box(0);
v___x_1832_ = lean_apply_1(v_f_1808_, v_typeAnalysis_1823_);
if (v_isShared_1830_ == 0)
{
lean_ctor_set(v___x_1829_, 1, v___x_1832_);
v___x_1834_ = v___x_1829_;
goto v_reusejp_1833_;
}
else
{
lean_object* v_reuseFailAlloc_1837_; 
v_reuseFailAlloc_1837_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1837_, 0, v_caches_1822_);
lean_ctor_set(v_reuseFailAlloc_1837_, 1, v___x_1832_);
lean_ctor_set(v_reuseFailAlloc_1837_, 2, v_target_1824_);
lean_ctor_set(v_reuseFailAlloc_1837_, 3, v_hypotheses_1825_);
lean_ctor_set(v_reuseFailAlloc_1837_, 4, v_eprBvProblem_1827_);
lean_ctor_set_uint8(v_reuseFailAlloc_1837_, sizeof(void*)*5, v_didChange_1826_);
v___x_1834_ = v_reuseFailAlloc_1837_;
goto v_reusejp_1833_;
}
v_reusejp_1833_:
{
lean_object* v___x_1835_; lean_object* v___x_1836_; 
v___x_1835_ = lean_st_ref_put(v_a_1810_, v___x_1834_);
v___x_1836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1836_, 0, v___x_1831_);
return v___x_1836_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis___boxed(lean_object* v_f_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_, lean_object* v_a_1843_, lean_object* v_a_1844_, lean_object* v_a_1845_, lean_object* v_a_1846_, lean_object* v_a_1847_, lean_object* v_a_1848_, lean_object* v_a_1849_, lean_object* v_a_1850_, lean_object* v_a_1851_){
_start:
{
lean_object* v_res_1852_; 
v_res_1852_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_modifyTypeAnalysis(v_f_1839_, v_a_1840_, v_a_1841_, v_a_1842_, v_a_1843_, v_a_1844_, v_a_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_);
lean_dec(v_a_1850_);
lean_dec_ref(v_a_1849_);
lean_dec(v_a_1848_);
lean_dec_ref(v_a_1847_);
lean_dec(v_a_1846_);
lean_dec_ref(v_a_1845_);
lean_dec(v_a_1844_);
lean_dec_ref(v_a_1843_);
lean_dec(v_a_1842_);
lean_dec(v_a_1841_);
lean_dec_ref(v_a_1840_);
return v_res_1852_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure___redArg(lean_object* v_n_1853_, lean_object* v_a_1854_){
_start:
{
lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v_typeAnalysis_1859_; lean_object* v_caches_1860_; lean_object* v_target_1861_; lean_object* v_hypotheses_1862_; uint8_t v_didChange_1863_; lean_object* v_eprBvProblem_1864_; lean_object* v___x_1866_; uint8_t v_isShared_1867_; uint8_t v_isSharedCheck_1886_; 
v___x_1856_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_1857_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_1858_ = lean_st_ref_take(v_a_1854_);
v_typeAnalysis_1859_ = lean_ctor_get(v___x_1858_, 1);
v_caches_1860_ = lean_ctor_get(v___x_1858_, 0);
v_target_1861_ = lean_ctor_get(v___x_1858_, 2);
v_hypotheses_1862_ = lean_ctor_get(v___x_1858_, 3);
v_didChange_1863_ = lean_ctor_get_uint8(v___x_1858_, sizeof(void*)*5);
v_eprBvProblem_1864_ = lean_ctor_get(v___x_1858_, 4);
v_isSharedCheck_1886_ = !lean_is_exclusive(v___x_1858_);
if (v_isSharedCheck_1886_ == 0)
{
v___x_1866_ = v___x_1858_;
v_isShared_1867_ = v_isSharedCheck_1886_;
goto v_resetjp_1865_;
}
else
{
lean_inc(v_eprBvProblem_1864_);
lean_inc(v_hypotheses_1862_);
lean_inc(v_target_1861_);
lean_inc(v_typeAnalysis_1859_);
lean_inc(v_caches_1860_);
lean_dec(v___x_1858_);
v___x_1866_ = lean_box(0);
v_isShared_1867_ = v_isSharedCheck_1886_;
goto v_resetjp_1865_;
}
v_resetjp_1865_:
{
lean_object* v_interestingStructures_1868_; lean_object* v_interestingEnums_1869_; lean_object* v_interestingMatchers_1870_; lean_object* v_uninteresting_1871_; lean_object* v___x_1873_; uint8_t v_isShared_1874_; uint8_t v_isSharedCheck_1885_; 
v_interestingStructures_1868_ = lean_ctor_get(v_typeAnalysis_1859_, 0);
v_interestingEnums_1869_ = lean_ctor_get(v_typeAnalysis_1859_, 1);
v_interestingMatchers_1870_ = lean_ctor_get(v_typeAnalysis_1859_, 2);
v_uninteresting_1871_ = lean_ctor_get(v_typeAnalysis_1859_, 3);
v_isSharedCheck_1885_ = !lean_is_exclusive(v_typeAnalysis_1859_);
if (v_isSharedCheck_1885_ == 0)
{
v___x_1873_ = v_typeAnalysis_1859_;
v_isShared_1874_ = v_isSharedCheck_1885_;
goto v_resetjp_1872_;
}
else
{
lean_inc(v_uninteresting_1871_);
lean_inc(v_interestingMatchers_1870_);
lean_inc(v_interestingEnums_1869_);
lean_inc(v_interestingStructures_1868_);
lean_dec(v_typeAnalysis_1859_);
v___x_1873_ = lean_box(0);
v_isShared_1874_ = v_isSharedCheck_1885_;
goto v_resetjp_1872_;
}
v_resetjp_1872_:
{
lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1878_; 
v___x_1875_ = lean_box(0);
v___x_1876_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_1856_, v___x_1857_, v_interestingStructures_1868_, v_n_1853_, v___x_1875_);
if (v_isShared_1874_ == 0)
{
lean_ctor_set(v___x_1873_, 0, v___x_1876_);
v___x_1878_ = v___x_1873_;
goto v_reusejp_1877_;
}
else
{
lean_object* v_reuseFailAlloc_1884_; 
v_reuseFailAlloc_1884_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1884_, 0, v___x_1876_);
lean_ctor_set(v_reuseFailAlloc_1884_, 1, v_interestingEnums_1869_);
lean_ctor_set(v_reuseFailAlloc_1884_, 2, v_interestingMatchers_1870_);
lean_ctor_set(v_reuseFailAlloc_1884_, 3, v_uninteresting_1871_);
v___x_1878_ = v_reuseFailAlloc_1884_;
goto v_reusejp_1877_;
}
v_reusejp_1877_:
{
lean_object* v___x_1880_; 
if (v_isShared_1867_ == 0)
{
lean_ctor_set(v___x_1866_, 1, v___x_1878_);
v___x_1880_ = v___x_1866_;
goto v_reusejp_1879_;
}
else
{
lean_object* v_reuseFailAlloc_1883_; 
v_reuseFailAlloc_1883_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1883_, 0, v_caches_1860_);
lean_ctor_set(v_reuseFailAlloc_1883_, 1, v___x_1878_);
lean_ctor_set(v_reuseFailAlloc_1883_, 2, v_target_1861_);
lean_ctor_set(v_reuseFailAlloc_1883_, 3, v_hypotheses_1862_);
lean_ctor_set(v_reuseFailAlloc_1883_, 4, v_eprBvProblem_1864_);
lean_ctor_set_uint8(v_reuseFailAlloc_1883_, sizeof(void*)*5, v_didChange_1863_);
v___x_1880_ = v_reuseFailAlloc_1883_;
goto v_reusejp_1879_;
}
v_reusejp_1879_:
{
lean_object* v___x_1881_; lean_object* v___x_1882_; 
v___x_1881_ = lean_st_ref_put(v_a_1854_, v___x_1880_);
v___x_1882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1882_, 0, v___x_1875_);
return v___x_1882_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure___redArg___boxed(lean_object* v_n_1887_, lean_object* v_a_1888_, lean_object* v_a_1889_){
_start:
{
lean_object* v_res_1890_; 
v_res_1890_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure___redArg(v_n_1887_, v_a_1888_);
lean_dec(v_a_1888_);
return v_res_1890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure(lean_object* v_n_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_, lean_object* v_a_1894_, lean_object* v_a_1895_, lean_object* v_a_1896_, lean_object* v_a_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_, lean_object* v_a_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_){
_start:
{
lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v_typeAnalysis_1907_; lean_object* v_caches_1908_; lean_object* v_target_1909_; lean_object* v_hypotheses_1910_; uint8_t v_didChange_1911_; lean_object* v_eprBvProblem_1912_; lean_object* v___x_1914_; uint8_t v_isShared_1915_; uint8_t v_isSharedCheck_1934_; 
v___x_1904_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_1905_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_1906_ = lean_st_ref_take(v_a_1893_);
v_typeAnalysis_1907_ = lean_ctor_get(v___x_1906_, 1);
v_caches_1908_ = lean_ctor_get(v___x_1906_, 0);
v_target_1909_ = lean_ctor_get(v___x_1906_, 2);
v_hypotheses_1910_ = lean_ctor_get(v___x_1906_, 3);
v_didChange_1911_ = lean_ctor_get_uint8(v___x_1906_, sizeof(void*)*5);
v_eprBvProblem_1912_ = lean_ctor_get(v___x_1906_, 4);
v_isSharedCheck_1934_ = !lean_is_exclusive(v___x_1906_);
if (v_isSharedCheck_1934_ == 0)
{
v___x_1914_ = v___x_1906_;
v_isShared_1915_ = v_isSharedCheck_1934_;
goto v_resetjp_1913_;
}
else
{
lean_inc(v_eprBvProblem_1912_);
lean_inc(v_hypotheses_1910_);
lean_inc(v_target_1909_);
lean_inc(v_typeAnalysis_1907_);
lean_inc(v_caches_1908_);
lean_dec(v___x_1906_);
v___x_1914_ = lean_box(0);
v_isShared_1915_ = v_isSharedCheck_1934_;
goto v_resetjp_1913_;
}
v_resetjp_1913_:
{
lean_object* v_interestingStructures_1916_; lean_object* v_interestingEnums_1917_; lean_object* v_interestingMatchers_1918_; lean_object* v_uninteresting_1919_; lean_object* v___x_1921_; uint8_t v_isShared_1922_; uint8_t v_isSharedCheck_1933_; 
v_interestingStructures_1916_ = lean_ctor_get(v_typeAnalysis_1907_, 0);
v_interestingEnums_1917_ = lean_ctor_get(v_typeAnalysis_1907_, 1);
v_interestingMatchers_1918_ = lean_ctor_get(v_typeAnalysis_1907_, 2);
v_uninteresting_1919_ = lean_ctor_get(v_typeAnalysis_1907_, 3);
v_isSharedCheck_1933_ = !lean_is_exclusive(v_typeAnalysis_1907_);
if (v_isSharedCheck_1933_ == 0)
{
v___x_1921_ = v_typeAnalysis_1907_;
v_isShared_1922_ = v_isSharedCheck_1933_;
goto v_resetjp_1920_;
}
else
{
lean_inc(v_uninteresting_1919_);
lean_inc(v_interestingMatchers_1918_);
lean_inc(v_interestingEnums_1917_);
lean_inc(v_interestingStructures_1916_);
lean_dec(v_typeAnalysis_1907_);
v___x_1921_ = lean_box(0);
v_isShared_1922_ = v_isSharedCheck_1933_;
goto v_resetjp_1920_;
}
v_resetjp_1920_:
{
lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1926_; 
v___x_1923_ = lean_box(0);
v___x_1924_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_1904_, v___x_1905_, v_interestingStructures_1916_, v_n_1891_, v___x_1923_);
if (v_isShared_1922_ == 0)
{
lean_ctor_set(v___x_1921_, 0, v___x_1924_);
v___x_1926_ = v___x_1921_;
goto v_reusejp_1925_;
}
else
{
lean_object* v_reuseFailAlloc_1932_; 
v_reuseFailAlloc_1932_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1932_, 0, v___x_1924_);
lean_ctor_set(v_reuseFailAlloc_1932_, 1, v_interestingEnums_1917_);
lean_ctor_set(v_reuseFailAlloc_1932_, 2, v_interestingMatchers_1918_);
lean_ctor_set(v_reuseFailAlloc_1932_, 3, v_uninteresting_1919_);
v___x_1926_ = v_reuseFailAlloc_1932_;
goto v_reusejp_1925_;
}
v_reusejp_1925_:
{
lean_object* v___x_1928_; 
if (v_isShared_1915_ == 0)
{
lean_ctor_set(v___x_1914_, 1, v___x_1926_);
v___x_1928_ = v___x_1914_;
goto v_reusejp_1927_;
}
else
{
lean_object* v_reuseFailAlloc_1931_; 
v_reuseFailAlloc_1931_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1931_, 0, v_caches_1908_);
lean_ctor_set(v_reuseFailAlloc_1931_, 1, v___x_1926_);
lean_ctor_set(v_reuseFailAlloc_1931_, 2, v_target_1909_);
lean_ctor_set(v_reuseFailAlloc_1931_, 3, v_hypotheses_1910_);
lean_ctor_set(v_reuseFailAlloc_1931_, 4, v_eprBvProblem_1912_);
lean_ctor_set_uint8(v_reuseFailAlloc_1931_, sizeof(void*)*5, v_didChange_1911_);
v___x_1928_ = v_reuseFailAlloc_1931_;
goto v_reusejp_1927_;
}
v_reusejp_1927_:
{
lean_object* v___x_1929_; lean_object* v___x_1930_; 
v___x_1929_ = lean_st_ref_put(v_a_1893_, v___x_1928_);
v___x_1930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1930_, 0, v___x_1923_);
return v___x_1930_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure___boxed(lean_object* v_n_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_, lean_object* v_a_1941_, lean_object* v_a_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_){
_start:
{
lean_object* v_res_1948_; 
v_res_1948_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingStructure(v_n_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_, v_a_1940_, v_a_1941_, v_a_1942_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_);
lean_dec(v_a_1946_);
lean_dec_ref(v_a_1945_);
lean_dec(v_a_1944_);
lean_dec_ref(v_a_1943_);
lean_dec(v_a_1942_);
lean_dec_ref(v_a_1941_);
lean_dec(v_a_1940_);
lean_dec_ref(v_a_1939_);
lean_dec(v_a_1938_);
lean_dec(v_a_1937_);
lean_dec_ref(v_a_1936_);
return v_res_1948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum___redArg(lean_object* v_n_1949_, lean_object* v_a_1950_){
_start:
{
lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v_typeAnalysis_1955_; lean_object* v_caches_1956_; lean_object* v_target_1957_; lean_object* v_hypotheses_1958_; uint8_t v_didChange_1959_; lean_object* v_eprBvProblem_1960_; lean_object* v___x_1962_; uint8_t v_isShared_1963_; uint8_t v_isSharedCheck_1982_; 
v___x_1952_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_1953_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_1954_ = lean_st_ref_take(v_a_1950_);
v_typeAnalysis_1955_ = lean_ctor_get(v___x_1954_, 1);
v_caches_1956_ = lean_ctor_get(v___x_1954_, 0);
v_target_1957_ = lean_ctor_get(v___x_1954_, 2);
v_hypotheses_1958_ = lean_ctor_get(v___x_1954_, 3);
v_didChange_1959_ = lean_ctor_get_uint8(v___x_1954_, sizeof(void*)*5);
v_eprBvProblem_1960_ = lean_ctor_get(v___x_1954_, 4);
v_isSharedCheck_1982_ = !lean_is_exclusive(v___x_1954_);
if (v_isSharedCheck_1982_ == 0)
{
v___x_1962_ = v___x_1954_;
v_isShared_1963_ = v_isSharedCheck_1982_;
goto v_resetjp_1961_;
}
else
{
lean_inc(v_eprBvProblem_1960_);
lean_inc(v_hypotheses_1958_);
lean_inc(v_target_1957_);
lean_inc(v_typeAnalysis_1955_);
lean_inc(v_caches_1956_);
lean_dec(v___x_1954_);
v___x_1962_ = lean_box(0);
v_isShared_1963_ = v_isSharedCheck_1982_;
goto v_resetjp_1961_;
}
v_resetjp_1961_:
{
lean_object* v_interestingStructures_1964_; lean_object* v_interestingEnums_1965_; lean_object* v_interestingMatchers_1966_; lean_object* v_uninteresting_1967_; lean_object* v___x_1969_; uint8_t v_isShared_1970_; uint8_t v_isSharedCheck_1981_; 
v_interestingStructures_1964_ = lean_ctor_get(v_typeAnalysis_1955_, 0);
v_interestingEnums_1965_ = lean_ctor_get(v_typeAnalysis_1955_, 1);
v_interestingMatchers_1966_ = lean_ctor_get(v_typeAnalysis_1955_, 2);
v_uninteresting_1967_ = lean_ctor_get(v_typeAnalysis_1955_, 3);
v_isSharedCheck_1981_ = !lean_is_exclusive(v_typeAnalysis_1955_);
if (v_isSharedCheck_1981_ == 0)
{
v___x_1969_ = v_typeAnalysis_1955_;
v_isShared_1970_ = v_isSharedCheck_1981_;
goto v_resetjp_1968_;
}
else
{
lean_inc(v_uninteresting_1967_);
lean_inc(v_interestingMatchers_1966_);
lean_inc(v_interestingEnums_1965_);
lean_inc(v_interestingStructures_1964_);
lean_dec(v_typeAnalysis_1955_);
v___x_1969_ = lean_box(0);
v_isShared_1970_ = v_isSharedCheck_1981_;
goto v_resetjp_1968_;
}
v_resetjp_1968_:
{
lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1974_; 
v___x_1971_ = lean_box(0);
v___x_1972_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_1952_, v___x_1953_, v_interestingEnums_1965_, v_n_1949_, v___x_1971_);
if (v_isShared_1970_ == 0)
{
lean_ctor_set(v___x_1969_, 1, v___x_1972_);
v___x_1974_ = v___x_1969_;
goto v_reusejp_1973_;
}
else
{
lean_object* v_reuseFailAlloc_1980_; 
v_reuseFailAlloc_1980_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1980_, 0, v_interestingStructures_1964_);
lean_ctor_set(v_reuseFailAlloc_1980_, 1, v___x_1972_);
lean_ctor_set(v_reuseFailAlloc_1980_, 2, v_interestingMatchers_1966_);
lean_ctor_set(v_reuseFailAlloc_1980_, 3, v_uninteresting_1967_);
v___x_1974_ = v_reuseFailAlloc_1980_;
goto v_reusejp_1973_;
}
v_reusejp_1973_:
{
lean_object* v___x_1976_; 
if (v_isShared_1963_ == 0)
{
lean_ctor_set(v___x_1962_, 1, v___x_1974_);
v___x_1976_ = v___x_1962_;
goto v_reusejp_1975_;
}
else
{
lean_object* v_reuseFailAlloc_1979_; 
v_reuseFailAlloc_1979_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1979_, 0, v_caches_1956_);
lean_ctor_set(v_reuseFailAlloc_1979_, 1, v___x_1974_);
lean_ctor_set(v_reuseFailAlloc_1979_, 2, v_target_1957_);
lean_ctor_set(v_reuseFailAlloc_1979_, 3, v_hypotheses_1958_);
lean_ctor_set(v_reuseFailAlloc_1979_, 4, v_eprBvProblem_1960_);
lean_ctor_set_uint8(v_reuseFailAlloc_1979_, sizeof(void*)*5, v_didChange_1959_);
v___x_1976_ = v_reuseFailAlloc_1979_;
goto v_reusejp_1975_;
}
v_reusejp_1975_:
{
lean_object* v___x_1977_; lean_object* v___x_1978_; 
v___x_1977_ = lean_st_ref_put(v_a_1950_, v___x_1976_);
v___x_1978_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1978_, 0, v___x_1971_);
return v___x_1978_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum___redArg___boxed(lean_object* v_n_1983_, lean_object* v_a_1984_, lean_object* v_a_1985_){
_start:
{
lean_object* v_res_1986_; 
v_res_1986_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum___redArg(v_n_1983_, v_a_1984_);
lean_dec(v_a_1984_);
return v_res_1986_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum(lean_object* v_n_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_, lean_object* v_a_1998_){
_start:
{
lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v_typeAnalysis_2003_; lean_object* v_caches_2004_; lean_object* v_target_2005_; lean_object* v_hypotheses_2006_; uint8_t v_didChange_2007_; lean_object* v_eprBvProblem_2008_; lean_object* v___x_2010_; uint8_t v_isShared_2011_; uint8_t v_isSharedCheck_2030_; 
v___x_2000_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_2001_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_2002_ = lean_st_ref_take(v_a_1989_);
v_typeAnalysis_2003_ = lean_ctor_get(v___x_2002_, 1);
v_caches_2004_ = lean_ctor_get(v___x_2002_, 0);
v_target_2005_ = lean_ctor_get(v___x_2002_, 2);
v_hypotheses_2006_ = lean_ctor_get(v___x_2002_, 3);
v_didChange_2007_ = lean_ctor_get_uint8(v___x_2002_, sizeof(void*)*5);
v_eprBvProblem_2008_ = lean_ctor_get(v___x_2002_, 4);
v_isSharedCheck_2030_ = !lean_is_exclusive(v___x_2002_);
if (v_isSharedCheck_2030_ == 0)
{
v___x_2010_ = v___x_2002_;
v_isShared_2011_ = v_isSharedCheck_2030_;
goto v_resetjp_2009_;
}
else
{
lean_inc(v_eprBvProblem_2008_);
lean_inc(v_hypotheses_2006_);
lean_inc(v_target_2005_);
lean_inc(v_typeAnalysis_2003_);
lean_inc(v_caches_2004_);
lean_dec(v___x_2002_);
v___x_2010_ = lean_box(0);
v_isShared_2011_ = v_isSharedCheck_2030_;
goto v_resetjp_2009_;
}
v_resetjp_2009_:
{
lean_object* v_interestingStructures_2012_; lean_object* v_interestingEnums_2013_; lean_object* v_interestingMatchers_2014_; lean_object* v_uninteresting_2015_; lean_object* v___x_2017_; uint8_t v_isShared_2018_; uint8_t v_isSharedCheck_2029_; 
v_interestingStructures_2012_ = lean_ctor_get(v_typeAnalysis_2003_, 0);
v_interestingEnums_2013_ = lean_ctor_get(v_typeAnalysis_2003_, 1);
v_interestingMatchers_2014_ = lean_ctor_get(v_typeAnalysis_2003_, 2);
v_uninteresting_2015_ = lean_ctor_get(v_typeAnalysis_2003_, 3);
v_isSharedCheck_2029_ = !lean_is_exclusive(v_typeAnalysis_2003_);
if (v_isSharedCheck_2029_ == 0)
{
v___x_2017_ = v_typeAnalysis_2003_;
v_isShared_2018_ = v_isSharedCheck_2029_;
goto v_resetjp_2016_;
}
else
{
lean_inc(v_uninteresting_2015_);
lean_inc(v_interestingMatchers_2014_);
lean_inc(v_interestingEnums_2013_);
lean_inc(v_interestingStructures_2012_);
lean_dec(v_typeAnalysis_2003_);
v___x_2017_ = lean_box(0);
v_isShared_2018_ = v_isSharedCheck_2029_;
goto v_resetjp_2016_;
}
v_resetjp_2016_:
{
lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2022_; 
v___x_2019_ = lean_box(0);
v___x_2020_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_2000_, v___x_2001_, v_interestingEnums_2013_, v_n_1987_, v___x_2019_);
if (v_isShared_2018_ == 0)
{
lean_ctor_set(v___x_2017_, 1, v___x_2020_);
v___x_2022_ = v___x_2017_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2028_; 
v_reuseFailAlloc_2028_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2028_, 0, v_interestingStructures_2012_);
lean_ctor_set(v_reuseFailAlloc_2028_, 1, v___x_2020_);
lean_ctor_set(v_reuseFailAlloc_2028_, 2, v_interestingMatchers_2014_);
lean_ctor_set(v_reuseFailAlloc_2028_, 3, v_uninteresting_2015_);
v___x_2022_ = v_reuseFailAlloc_2028_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
lean_object* v___x_2024_; 
if (v_isShared_2011_ == 0)
{
lean_ctor_set(v___x_2010_, 1, v___x_2022_);
v___x_2024_ = v___x_2010_;
goto v_reusejp_2023_;
}
else
{
lean_object* v_reuseFailAlloc_2027_; 
v_reuseFailAlloc_2027_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2027_, 0, v_caches_2004_);
lean_ctor_set(v_reuseFailAlloc_2027_, 1, v___x_2022_);
lean_ctor_set(v_reuseFailAlloc_2027_, 2, v_target_2005_);
lean_ctor_set(v_reuseFailAlloc_2027_, 3, v_hypotheses_2006_);
lean_ctor_set(v_reuseFailAlloc_2027_, 4, v_eprBvProblem_2008_);
lean_ctor_set_uint8(v_reuseFailAlloc_2027_, sizeof(void*)*5, v_didChange_2007_);
v___x_2024_ = v_reuseFailAlloc_2027_;
goto v_reusejp_2023_;
}
v_reusejp_2023_:
{
lean_object* v___x_2025_; lean_object* v___x_2026_; 
v___x_2025_ = lean_st_ref_put(v_a_1989_, v___x_2024_);
v___x_2026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2026_, 0, v___x_2019_);
return v___x_2026_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum___boxed(lean_object* v_n_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_, lean_object* v_a_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_, lean_object* v_a_2039_, lean_object* v_a_2040_, lean_object* v_a_2041_, lean_object* v_a_2042_, lean_object* v_a_2043_){
_start:
{
lean_object* v_res_2044_; 
v_res_2044_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingEnum(v_n_2031_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_, v_a_2036_, v_a_2037_, v_a_2038_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_);
lean_dec(v_a_2042_);
lean_dec_ref(v_a_2041_);
lean_dec(v_a_2040_);
lean_dec_ref(v_a_2039_);
lean_dec(v_a_2038_);
lean_dec_ref(v_a_2037_);
lean_dec(v_a_2036_);
lean_dec_ref(v_a_2035_);
lean_dec(v_a_2034_);
lean_dec(v_a_2033_);
lean_dec_ref(v_a_2032_);
return v_res_2044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher___redArg(lean_object* v_n_2045_, lean_object* v_k_2046_, lean_object* v_a_2047_){
_start:
{
lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v_typeAnalysis_2052_; lean_object* v_caches_2053_; lean_object* v_target_2054_; lean_object* v_hypotheses_2055_; uint8_t v_didChange_2056_; lean_object* v_eprBvProblem_2057_; lean_object* v___x_2059_; uint8_t v_isShared_2060_; uint8_t v_isSharedCheck_2079_; 
v___x_2049_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_2050_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_2051_ = lean_st_ref_take(v_a_2047_);
v_typeAnalysis_2052_ = lean_ctor_get(v___x_2051_, 1);
v_caches_2053_ = lean_ctor_get(v___x_2051_, 0);
v_target_2054_ = lean_ctor_get(v___x_2051_, 2);
v_hypotheses_2055_ = lean_ctor_get(v___x_2051_, 3);
v_didChange_2056_ = lean_ctor_get_uint8(v___x_2051_, sizeof(void*)*5);
v_eprBvProblem_2057_ = lean_ctor_get(v___x_2051_, 4);
v_isSharedCheck_2079_ = !lean_is_exclusive(v___x_2051_);
if (v_isSharedCheck_2079_ == 0)
{
v___x_2059_ = v___x_2051_;
v_isShared_2060_ = v_isSharedCheck_2079_;
goto v_resetjp_2058_;
}
else
{
lean_inc(v_eprBvProblem_2057_);
lean_inc(v_hypotheses_2055_);
lean_inc(v_target_2054_);
lean_inc(v_typeAnalysis_2052_);
lean_inc(v_caches_2053_);
lean_dec(v___x_2051_);
v___x_2059_ = lean_box(0);
v_isShared_2060_ = v_isSharedCheck_2079_;
goto v_resetjp_2058_;
}
v_resetjp_2058_:
{
lean_object* v_interestingStructures_2061_; lean_object* v_interestingEnums_2062_; lean_object* v_interestingMatchers_2063_; lean_object* v_uninteresting_2064_; lean_object* v___x_2066_; uint8_t v_isShared_2067_; uint8_t v_isSharedCheck_2078_; 
v_interestingStructures_2061_ = lean_ctor_get(v_typeAnalysis_2052_, 0);
v_interestingEnums_2062_ = lean_ctor_get(v_typeAnalysis_2052_, 1);
v_interestingMatchers_2063_ = lean_ctor_get(v_typeAnalysis_2052_, 2);
v_uninteresting_2064_ = lean_ctor_get(v_typeAnalysis_2052_, 3);
v_isSharedCheck_2078_ = !lean_is_exclusive(v_typeAnalysis_2052_);
if (v_isSharedCheck_2078_ == 0)
{
v___x_2066_ = v_typeAnalysis_2052_;
v_isShared_2067_ = v_isSharedCheck_2078_;
goto v_resetjp_2065_;
}
else
{
lean_inc(v_uninteresting_2064_);
lean_inc(v_interestingMatchers_2063_);
lean_inc(v_interestingEnums_2062_);
lean_inc(v_interestingStructures_2061_);
lean_dec(v_typeAnalysis_2052_);
v___x_2066_ = lean_box(0);
v_isShared_2067_ = v_isSharedCheck_2078_;
goto v_resetjp_2065_;
}
v_resetjp_2065_:
{
lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2071_; 
v___x_2068_ = lean_box(0);
v___x_2069_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_2049_, v___x_2050_, v_interestingMatchers_2063_, v_n_2045_, v_k_2046_);
if (v_isShared_2067_ == 0)
{
lean_ctor_set(v___x_2066_, 2, v___x_2069_);
v___x_2071_ = v___x_2066_;
goto v_reusejp_2070_;
}
else
{
lean_object* v_reuseFailAlloc_2077_; 
v_reuseFailAlloc_2077_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2077_, 0, v_interestingStructures_2061_);
lean_ctor_set(v_reuseFailAlloc_2077_, 1, v_interestingEnums_2062_);
lean_ctor_set(v_reuseFailAlloc_2077_, 2, v___x_2069_);
lean_ctor_set(v_reuseFailAlloc_2077_, 3, v_uninteresting_2064_);
v___x_2071_ = v_reuseFailAlloc_2077_;
goto v_reusejp_2070_;
}
v_reusejp_2070_:
{
lean_object* v___x_2073_; 
if (v_isShared_2060_ == 0)
{
lean_ctor_set(v___x_2059_, 1, v___x_2071_);
v___x_2073_ = v___x_2059_;
goto v_reusejp_2072_;
}
else
{
lean_object* v_reuseFailAlloc_2076_; 
v_reuseFailAlloc_2076_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2076_, 0, v_caches_2053_);
lean_ctor_set(v_reuseFailAlloc_2076_, 1, v___x_2071_);
lean_ctor_set(v_reuseFailAlloc_2076_, 2, v_target_2054_);
lean_ctor_set(v_reuseFailAlloc_2076_, 3, v_hypotheses_2055_);
lean_ctor_set(v_reuseFailAlloc_2076_, 4, v_eprBvProblem_2057_);
lean_ctor_set_uint8(v_reuseFailAlloc_2076_, sizeof(void*)*5, v_didChange_2056_);
v___x_2073_ = v_reuseFailAlloc_2076_;
goto v_reusejp_2072_;
}
v_reusejp_2072_:
{
lean_object* v___x_2074_; lean_object* v___x_2075_; 
v___x_2074_ = lean_st_ref_put(v_a_2047_, v___x_2073_);
v___x_2075_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2075_, 0, v___x_2068_);
return v___x_2075_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher___redArg___boxed(lean_object* v_n_2080_, lean_object* v_k_2081_, lean_object* v_a_2082_, lean_object* v_a_2083_){
_start:
{
lean_object* v_res_2084_; 
v_res_2084_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher___redArg(v_n_2080_, v_k_2081_, v_a_2082_);
lean_dec(v_a_2082_);
return v_res_2084_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher(lean_object* v_n_2085_, lean_object* v_k_2086_, lean_object* v_a_2087_, lean_object* v_a_2088_, lean_object* v_a_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_, lean_object* v_a_2092_, lean_object* v_a_2093_, lean_object* v_a_2094_, lean_object* v_a_2095_, lean_object* v_a_2096_, lean_object* v_a_2097_){
_start:
{
lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v_typeAnalysis_2102_; lean_object* v_caches_2103_; lean_object* v_target_2104_; lean_object* v_hypotheses_2105_; uint8_t v_didChange_2106_; lean_object* v_eprBvProblem_2107_; lean_object* v___x_2109_; uint8_t v_isShared_2110_; uint8_t v_isSharedCheck_2129_; 
v___x_2099_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_2100_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_2101_ = lean_st_ref_take(v_a_2088_);
v_typeAnalysis_2102_ = lean_ctor_get(v___x_2101_, 1);
v_caches_2103_ = lean_ctor_get(v___x_2101_, 0);
v_target_2104_ = lean_ctor_get(v___x_2101_, 2);
v_hypotheses_2105_ = lean_ctor_get(v___x_2101_, 3);
v_didChange_2106_ = lean_ctor_get_uint8(v___x_2101_, sizeof(void*)*5);
v_eprBvProblem_2107_ = lean_ctor_get(v___x_2101_, 4);
v_isSharedCheck_2129_ = !lean_is_exclusive(v___x_2101_);
if (v_isSharedCheck_2129_ == 0)
{
v___x_2109_ = v___x_2101_;
v_isShared_2110_ = v_isSharedCheck_2129_;
goto v_resetjp_2108_;
}
else
{
lean_inc(v_eprBvProblem_2107_);
lean_inc(v_hypotheses_2105_);
lean_inc(v_target_2104_);
lean_inc(v_typeAnalysis_2102_);
lean_inc(v_caches_2103_);
lean_dec(v___x_2101_);
v___x_2109_ = lean_box(0);
v_isShared_2110_ = v_isSharedCheck_2129_;
goto v_resetjp_2108_;
}
v_resetjp_2108_:
{
lean_object* v_interestingStructures_2111_; lean_object* v_interestingEnums_2112_; lean_object* v_interestingMatchers_2113_; lean_object* v_uninteresting_2114_; lean_object* v___x_2116_; uint8_t v_isShared_2117_; uint8_t v_isSharedCheck_2128_; 
v_interestingStructures_2111_ = lean_ctor_get(v_typeAnalysis_2102_, 0);
v_interestingEnums_2112_ = lean_ctor_get(v_typeAnalysis_2102_, 1);
v_interestingMatchers_2113_ = lean_ctor_get(v_typeAnalysis_2102_, 2);
v_uninteresting_2114_ = lean_ctor_get(v_typeAnalysis_2102_, 3);
v_isSharedCheck_2128_ = !lean_is_exclusive(v_typeAnalysis_2102_);
if (v_isSharedCheck_2128_ == 0)
{
v___x_2116_ = v_typeAnalysis_2102_;
v_isShared_2117_ = v_isSharedCheck_2128_;
goto v_resetjp_2115_;
}
else
{
lean_inc(v_uninteresting_2114_);
lean_inc(v_interestingMatchers_2113_);
lean_inc(v_interestingEnums_2112_);
lean_inc(v_interestingStructures_2111_);
lean_dec(v_typeAnalysis_2102_);
v___x_2116_ = lean_box(0);
v_isShared_2117_ = v_isSharedCheck_2128_;
goto v_resetjp_2115_;
}
v_resetjp_2115_:
{
lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2121_; 
v___x_2118_ = lean_box(0);
v___x_2119_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_2099_, v___x_2100_, v_interestingMatchers_2113_, v_n_2085_, v_k_2086_);
if (v_isShared_2117_ == 0)
{
lean_ctor_set(v___x_2116_, 2, v___x_2119_);
v___x_2121_ = v___x_2116_;
goto v_reusejp_2120_;
}
else
{
lean_object* v_reuseFailAlloc_2127_; 
v_reuseFailAlloc_2127_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2127_, 0, v_interestingStructures_2111_);
lean_ctor_set(v_reuseFailAlloc_2127_, 1, v_interestingEnums_2112_);
lean_ctor_set(v_reuseFailAlloc_2127_, 2, v___x_2119_);
lean_ctor_set(v_reuseFailAlloc_2127_, 3, v_uninteresting_2114_);
v___x_2121_ = v_reuseFailAlloc_2127_;
goto v_reusejp_2120_;
}
v_reusejp_2120_:
{
lean_object* v___x_2123_; 
if (v_isShared_2110_ == 0)
{
lean_ctor_set(v___x_2109_, 1, v___x_2121_);
v___x_2123_ = v___x_2109_;
goto v_reusejp_2122_;
}
else
{
lean_object* v_reuseFailAlloc_2126_; 
v_reuseFailAlloc_2126_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2126_, 0, v_caches_2103_);
lean_ctor_set(v_reuseFailAlloc_2126_, 1, v___x_2121_);
lean_ctor_set(v_reuseFailAlloc_2126_, 2, v_target_2104_);
lean_ctor_set(v_reuseFailAlloc_2126_, 3, v_hypotheses_2105_);
lean_ctor_set(v_reuseFailAlloc_2126_, 4, v_eprBvProblem_2107_);
lean_ctor_set_uint8(v_reuseFailAlloc_2126_, sizeof(void*)*5, v_didChange_2106_);
v___x_2123_ = v_reuseFailAlloc_2126_;
goto v_reusejp_2122_;
}
v_reusejp_2122_:
{
lean_object* v___x_2124_; lean_object* v___x_2125_; 
v___x_2124_ = lean_st_ref_put(v_a_2088_, v___x_2123_);
v___x_2125_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2125_, 0, v___x_2118_);
return v___x_2125_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher___boxed(lean_object* v_n_2130_, lean_object* v_k_2131_, lean_object* v_a_2132_, lean_object* v_a_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_, lean_object* v_a_2140_, lean_object* v_a_2141_, lean_object* v_a_2142_, lean_object* v_a_2143_){
_start:
{
lean_object* v_res_2144_; 
v_res_2144_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markInterestingMatcher(v_n_2130_, v_k_2131_, v_a_2132_, v_a_2133_, v_a_2134_, v_a_2135_, v_a_2136_, v_a_2137_, v_a_2138_, v_a_2139_, v_a_2140_, v_a_2141_, v_a_2142_);
lean_dec(v_a_2142_);
lean_dec_ref(v_a_2141_);
lean_dec(v_a_2140_);
lean_dec_ref(v_a_2139_);
lean_dec(v_a_2138_);
lean_dec_ref(v_a_2137_);
lean_dec(v_a_2136_);
lean_dec_ref(v_a_2135_);
lean_dec(v_a_2134_);
lean_dec(v_a_2133_);
lean_dec_ref(v_a_2132_);
return v_res_2144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst___redArg(lean_object* v_n_2145_, lean_object* v_a_2146_){
_start:
{
lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v_typeAnalysis_2151_; lean_object* v_caches_2152_; lean_object* v_target_2153_; lean_object* v_hypotheses_2154_; uint8_t v_didChange_2155_; lean_object* v_eprBvProblem_2156_; lean_object* v___x_2158_; uint8_t v_isShared_2159_; uint8_t v_isSharedCheck_2178_; 
v___x_2148_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_2149_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_2150_ = lean_st_ref_take(v_a_2146_);
v_typeAnalysis_2151_ = lean_ctor_get(v___x_2150_, 1);
v_caches_2152_ = lean_ctor_get(v___x_2150_, 0);
v_target_2153_ = lean_ctor_get(v___x_2150_, 2);
v_hypotheses_2154_ = lean_ctor_get(v___x_2150_, 3);
v_didChange_2155_ = lean_ctor_get_uint8(v___x_2150_, sizeof(void*)*5);
v_eprBvProblem_2156_ = lean_ctor_get(v___x_2150_, 4);
v_isSharedCheck_2178_ = !lean_is_exclusive(v___x_2150_);
if (v_isSharedCheck_2178_ == 0)
{
v___x_2158_ = v___x_2150_;
v_isShared_2159_ = v_isSharedCheck_2178_;
goto v_resetjp_2157_;
}
else
{
lean_inc(v_eprBvProblem_2156_);
lean_inc(v_hypotheses_2154_);
lean_inc(v_target_2153_);
lean_inc(v_typeAnalysis_2151_);
lean_inc(v_caches_2152_);
lean_dec(v___x_2150_);
v___x_2158_ = lean_box(0);
v_isShared_2159_ = v_isSharedCheck_2178_;
goto v_resetjp_2157_;
}
v_resetjp_2157_:
{
lean_object* v_interestingStructures_2160_; lean_object* v_interestingEnums_2161_; lean_object* v_interestingMatchers_2162_; lean_object* v_uninteresting_2163_; lean_object* v___x_2165_; uint8_t v_isShared_2166_; uint8_t v_isSharedCheck_2177_; 
v_interestingStructures_2160_ = lean_ctor_get(v_typeAnalysis_2151_, 0);
v_interestingEnums_2161_ = lean_ctor_get(v_typeAnalysis_2151_, 1);
v_interestingMatchers_2162_ = lean_ctor_get(v_typeAnalysis_2151_, 2);
v_uninteresting_2163_ = lean_ctor_get(v_typeAnalysis_2151_, 3);
v_isSharedCheck_2177_ = !lean_is_exclusive(v_typeAnalysis_2151_);
if (v_isSharedCheck_2177_ == 0)
{
v___x_2165_ = v_typeAnalysis_2151_;
v_isShared_2166_ = v_isSharedCheck_2177_;
goto v_resetjp_2164_;
}
else
{
lean_inc(v_uninteresting_2163_);
lean_inc(v_interestingMatchers_2162_);
lean_inc(v_interestingEnums_2161_);
lean_inc(v_interestingStructures_2160_);
lean_dec(v_typeAnalysis_2151_);
v___x_2165_ = lean_box(0);
v_isShared_2166_ = v_isSharedCheck_2177_;
goto v_resetjp_2164_;
}
v_resetjp_2164_:
{
lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2170_; 
v___x_2167_ = lean_box(0);
v___x_2168_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_2148_, v___x_2149_, v_uninteresting_2163_, v_n_2145_, v___x_2167_);
if (v_isShared_2166_ == 0)
{
lean_ctor_set(v___x_2165_, 3, v___x_2168_);
v___x_2170_ = v___x_2165_;
goto v_reusejp_2169_;
}
else
{
lean_object* v_reuseFailAlloc_2176_; 
v_reuseFailAlloc_2176_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2176_, 0, v_interestingStructures_2160_);
lean_ctor_set(v_reuseFailAlloc_2176_, 1, v_interestingEnums_2161_);
lean_ctor_set(v_reuseFailAlloc_2176_, 2, v_interestingMatchers_2162_);
lean_ctor_set(v_reuseFailAlloc_2176_, 3, v___x_2168_);
v___x_2170_ = v_reuseFailAlloc_2176_;
goto v_reusejp_2169_;
}
v_reusejp_2169_:
{
lean_object* v___x_2172_; 
if (v_isShared_2159_ == 0)
{
lean_ctor_set(v___x_2158_, 1, v___x_2170_);
v___x_2172_ = v___x_2158_;
goto v_reusejp_2171_;
}
else
{
lean_object* v_reuseFailAlloc_2175_; 
v_reuseFailAlloc_2175_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2175_, 0, v_caches_2152_);
lean_ctor_set(v_reuseFailAlloc_2175_, 1, v___x_2170_);
lean_ctor_set(v_reuseFailAlloc_2175_, 2, v_target_2153_);
lean_ctor_set(v_reuseFailAlloc_2175_, 3, v_hypotheses_2154_);
lean_ctor_set(v_reuseFailAlloc_2175_, 4, v_eprBvProblem_2156_);
lean_ctor_set_uint8(v_reuseFailAlloc_2175_, sizeof(void*)*5, v_didChange_2155_);
v___x_2172_ = v_reuseFailAlloc_2175_;
goto v_reusejp_2171_;
}
v_reusejp_2171_:
{
lean_object* v___x_2173_; lean_object* v___x_2174_; 
v___x_2173_ = lean_st_ref_put(v_a_2146_, v___x_2172_);
v___x_2174_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2174_, 0, v___x_2167_);
return v___x_2174_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst___redArg___boxed(lean_object* v_n_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_){
_start:
{
lean_object* v_res_2182_; 
v_res_2182_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst___redArg(v_n_2179_, v_a_2180_);
lean_dec(v_a_2180_);
return v_res_2182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst(lean_object* v_n_2183_, lean_object* v_a_2184_, lean_object* v_a_2185_, lean_object* v_a_2186_, lean_object* v_a_2187_, lean_object* v_a_2188_, lean_object* v_a_2189_, lean_object* v_a_2190_, lean_object* v_a_2191_, lean_object* v_a_2192_, lean_object* v_a_2193_, lean_object* v_a_2194_){
_start:
{
lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v_typeAnalysis_2199_; lean_object* v_caches_2200_; lean_object* v_target_2201_; lean_object* v_hypotheses_2202_; uint8_t v_didChange_2203_; lean_object* v_eprBvProblem_2204_; lean_object* v___x_2206_; uint8_t v_isShared_2207_; uint8_t v_isSharedCheck_2226_; 
v___x_2196_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__0));
v___x_2197_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_lookupInterestingStructure___redArg___closed__1));
v___x_2198_ = lean_st_ref_take(v_a_2185_);
v_typeAnalysis_2199_ = lean_ctor_get(v___x_2198_, 1);
v_caches_2200_ = lean_ctor_get(v___x_2198_, 0);
v_target_2201_ = lean_ctor_get(v___x_2198_, 2);
v_hypotheses_2202_ = lean_ctor_get(v___x_2198_, 3);
v_didChange_2203_ = lean_ctor_get_uint8(v___x_2198_, sizeof(void*)*5);
v_eprBvProblem_2204_ = lean_ctor_get(v___x_2198_, 4);
v_isSharedCheck_2226_ = !lean_is_exclusive(v___x_2198_);
if (v_isSharedCheck_2226_ == 0)
{
v___x_2206_ = v___x_2198_;
v_isShared_2207_ = v_isSharedCheck_2226_;
goto v_resetjp_2205_;
}
else
{
lean_inc(v_eprBvProblem_2204_);
lean_inc(v_hypotheses_2202_);
lean_inc(v_target_2201_);
lean_inc(v_typeAnalysis_2199_);
lean_inc(v_caches_2200_);
lean_dec(v___x_2198_);
v___x_2206_ = lean_box(0);
v_isShared_2207_ = v_isSharedCheck_2226_;
goto v_resetjp_2205_;
}
v_resetjp_2205_:
{
lean_object* v_interestingStructures_2208_; lean_object* v_interestingEnums_2209_; lean_object* v_interestingMatchers_2210_; lean_object* v_uninteresting_2211_; lean_object* v___x_2213_; uint8_t v_isShared_2214_; uint8_t v_isSharedCheck_2225_; 
v_interestingStructures_2208_ = lean_ctor_get(v_typeAnalysis_2199_, 0);
v_interestingEnums_2209_ = lean_ctor_get(v_typeAnalysis_2199_, 1);
v_interestingMatchers_2210_ = lean_ctor_get(v_typeAnalysis_2199_, 2);
v_uninteresting_2211_ = lean_ctor_get(v_typeAnalysis_2199_, 3);
v_isSharedCheck_2225_ = !lean_is_exclusive(v_typeAnalysis_2199_);
if (v_isSharedCheck_2225_ == 0)
{
v___x_2213_ = v_typeAnalysis_2199_;
v_isShared_2214_ = v_isSharedCheck_2225_;
goto v_resetjp_2212_;
}
else
{
lean_inc(v_uninteresting_2211_);
lean_inc(v_interestingMatchers_2210_);
lean_inc(v_interestingEnums_2209_);
lean_inc(v_interestingStructures_2208_);
lean_dec(v_typeAnalysis_2199_);
v___x_2213_ = lean_box(0);
v_isShared_2214_ = v_isSharedCheck_2225_;
goto v_resetjp_2212_;
}
v_resetjp_2212_:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2218_; 
v___x_2215_ = lean_box(0);
v___x_2216_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___x_2196_, v___x_2197_, v_uninteresting_2211_, v_n_2183_, v___x_2215_);
if (v_isShared_2214_ == 0)
{
lean_ctor_set(v___x_2213_, 3, v___x_2216_);
v___x_2218_ = v___x_2213_;
goto v_reusejp_2217_;
}
else
{
lean_object* v_reuseFailAlloc_2224_; 
v_reuseFailAlloc_2224_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2224_, 0, v_interestingStructures_2208_);
lean_ctor_set(v_reuseFailAlloc_2224_, 1, v_interestingEnums_2209_);
lean_ctor_set(v_reuseFailAlloc_2224_, 2, v_interestingMatchers_2210_);
lean_ctor_set(v_reuseFailAlloc_2224_, 3, v___x_2216_);
v___x_2218_ = v_reuseFailAlloc_2224_;
goto v_reusejp_2217_;
}
v_reusejp_2217_:
{
lean_object* v___x_2220_; 
if (v_isShared_2207_ == 0)
{
lean_ctor_set(v___x_2206_, 1, v___x_2218_);
v___x_2220_ = v___x_2206_;
goto v_reusejp_2219_;
}
else
{
lean_object* v_reuseFailAlloc_2223_; 
v_reuseFailAlloc_2223_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2223_, 0, v_caches_2200_);
lean_ctor_set(v_reuseFailAlloc_2223_, 1, v___x_2218_);
lean_ctor_set(v_reuseFailAlloc_2223_, 2, v_target_2201_);
lean_ctor_set(v_reuseFailAlloc_2223_, 3, v_hypotheses_2202_);
lean_ctor_set(v_reuseFailAlloc_2223_, 4, v_eprBvProblem_2204_);
lean_ctor_set_uint8(v_reuseFailAlloc_2223_, sizeof(void*)*5, v_didChange_2203_);
v___x_2220_ = v_reuseFailAlloc_2223_;
goto v_reusejp_2219_;
}
v_reusejp_2219_:
{
lean_object* v___x_2221_; lean_object* v___x_2222_; 
v___x_2221_ = lean_st_ref_put(v_a_2185_, v___x_2220_);
v___x_2222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2222_, 0, v___x_2215_);
return v___x_2222_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst___boxed(lean_object* v_n_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_, lean_object* v_a_2233_, lean_object* v_a_2234_, lean_object* v_a_2235_, lean_object* v_a_2236_, lean_object* v_a_2237_, lean_object* v_a_2238_, lean_object* v_a_2239_){
_start:
{
lean_object* v_res_2240_; 
v_res_2240_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_markUninterestingConst(v_n_2227_, v_a_2228_, v_a_2229_, v_a_2230_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_, v_a_2236_, v_a_2237_, v_a_2238_);
lean_dec(v_a_2238_);
lean_dec_ref(v_a_2237_);
lean_dec(v_a_2236_);
lean_dec_ref(v_a_2235_);
lean_dec(v_a_2234_);
lean_dec_ref(v_a_2233_);
lean_dec(v_a_2232_);
lean_dec_ref(v_a_2231_);
lean_dec(v_a_2230_);
lean_dec(v_a_2229_);
lean_dec_ref(v_a_2228_);
return v_res_2240_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; 
v___x_2241_ = lean_box(0);
v___x_2242_ = lean_unsigned_to_nat(16u);
v___x_2243_ = lean_mk_array(v___x_2242_, v___x_2241_);
return v___x_2243_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; 
v___x_2244_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__0);
v___x_2245_ = lean_unsigned_to_nat(0u);
v___x_2246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2246_, 0, v___x_2245_);
lean_ctor_set(v___x_2246_, 1, v___x_2244_);
return v___x_2246_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2(void){
_start:
{
lean_object* v___x_2247_; lean_object* v___x_2248_; 
v___x_2247_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__1);
v___x_2248_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2248_, 0, v___x_2247_);
lean_ctor_set(v___x_2248_, 1, v___x_2247_);
lean_ctor_set(v___x_2248_, 2, v___x_2247_);
lean_ctor_set(v___x_2248_, 3, v___x_2247_);
return v___x_2248_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4(void){
_start:
{
lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; 
v___x_2251_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_instInhabitedTarget_default___closed__0));
v___x_2252_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__1);
v___x_2253_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_2253_, 0, v___x_2252_);
lean_ctor_set(v___x_2253_, 1, v___x_2252_);
lean_ctor_set(v___x_2253_, 2, v___x_2252_);
lean_ctor_set(v___x_2253_, 3, v___x_2252_);
lean_ctor_set(v___x_2253_, 4, v___x_2251_);
lean_ctor_set(v___x_2253_, 5, v___x_2251_);
lean_ctor_set(v___x_2253_, 6, v___x_2252_);
return v___x_2253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg(lean_object* v_ctx_2254_, lean_object* v_target_2255_, lean_object* v_x_2256_, lean_object* v_a_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_){
_start:
{
lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; uint8_t v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; 
v___x_2267_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2);
v___x_2268_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2);
v___x_2269_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__3));
v___x_2270_ = 0;
v___x_2271_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4);
v___x_2272_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_2272_, 0, v___x_2267_);
lean_ctor_set(v___x_2272_, 1, v___x_2268_);
lean_ctor_set(v___x_2272_, 2, v_target_2255_);
lean_ctor_set(v___x_2272_, 3, v___x_2269_);
lean_ctor_set(v___x_2272_, 4, v___x_2271_);
lean_ctor_set_uint8(v___x_2272_, sizeof(void*)*5, v___x_2270_);
v___x_2273_ = lean_st_mk_ref(v___x_2272_);
lean_inc(v_a_2265_);
lean_inc_ref(v_a_2264_);
lean_inc(v_a_2263_);
lean_inc_ref(v_a_2262_);
lean_inc(v_a_2261_);
lean_inc_ref(v_a_2260_);
lean_inc(v_a_2259_);
lean_inc_ref(v_a_2258_);
lean_inc(v_a_2257_);
lean_inc(v___x_2273_);
v___x_2274_ = lean_apply_12(v_x_2256_, v_ctx_2254_, v___x_2273_, v_a_2257_, v_a_2258_, v_a_2259_, v_a_2260_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, lean_box(0));
if (lean_obj_tag(v___x_2274_) == 0)
{
lean_object* v_a_2275_; lean_object* v___x_2277_; uint8_t v_isShared_2278_; uint8_t v_isSharedCheck_2284_; 
v_a_2275_ = lean_ctor_get(v___x_2274_, 0);
v_isSharedCheck_2284_ = !lean_is_exclusive(v___x_2274_);
if (v_isSharedCheck_2284_ == 0)
{
v___x_2277_ = v___x_2274_;
v_isShared_2278_ = v_isSharedCheck_2284_;
goto v_resetjp_2276_;
}
else
{
lean_inc(v_a_2275_);
lean_dec(v___x_2274_);
v___x_2277_ = lean_box(0);
v_isShared_2278_ = v_isSharedCheck_2284_;
goto v_resetjp_2276_;
}
v_resetjp_2276_:
{
lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2282_; 
v___x_2279_ = lean_st_ref_get(v___x_2273_);
lean_dec(v___x_2273_);
v___x_2280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2280_, 0, v_a_2275_);
lean_ctor_set(v___x_2280_, 1, v___x_2279_);
if (v_isShared_2278_ == 0)
{
lean_ctor_set(v___x_2277_, 0, v___x_2280_);
v___x_2282_ = v___x_2277_;
goto v_reusejp_2281_;
}
else
{
lean_object* v_reuseFailAlloc_2283_; 
v_reuseFailAlloc_2283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2283_, 0, v___x_2280_);
v___x_2282_ = v_reuseFailAlloc_2283_;
goto v_reusejp_2281_;
}
v_reusejp_2281_:
{
return v___x_2282_;
}
}
}
else
{
lean_object* v_a_2285_; lean_object* v___x_2287_; uint8_t v_isShared_2288_; uint8_t v_isSharedCheck_2292_; 
lean_dec(v___x_2273_);
v_a_2285_ = lean_ctor_get(v___x_2274_, 0);
v_isSharedCheck_2292_ = !lean_is_exclusive(v___x_2274_);
if (v_isSharedCheck_2292_ == 0)
{
v___x_2287_ = v___x_2274_;
v_isShared_2288_ = v_isSharedCheck_2292_;
goto v_resetjp_2286_;
}
else
{
lean_inc(v_a_2285_);
lean_dec(v___x_2274_);
v___x_2287_ = lean_box(0);
v_isShared_2288_ = v_isSharedCheck_2292_;
goto v_resetjp_2286_;
}
v_resetjp_2286_:
{
lean_object* v___x_2290_; 
if (v_isShared_2288_ == 0)
{
v___x_2290_ = v___x_2287_;
goto v_reusejp_2289_;
}
else
{
lean_object* v_reuseFailAlloc_2291_; 
v_reuseFailAlloc_2291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2291_, 0, v_a_2285_);
v___x_2290_ = v_reuseFailAlloc_2291_;
goto v_reusejp_2289_;
}
v_reusejp_2289_:
{
return v___x_2290_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___boxed(lean_object* v_ctx_2293_, lean_object* v_target_2294_, lean_object* v_x_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_, lean_object* v_a_2298_, lean_object* v_a_2299_, lean_object* v_a_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_){
_start:
{
lean_object* v_res_2306_; 
v_res_2306_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg(v_ctx_2293_, v_target_2294_, v_x_2295_, v_a_2296_, v_a_2297_, v_a_2298_, v_a_2299_, v_a_2300_, v_a_2301_, v_a_2302_, v_a_2303_, v_a_2304_);
lean_dec(v_a_2304_);
lean_dec_ref(v_a_2303_);
lean_dec(v_a_2302_);
lean_dec_ref(v_a_2301_);
lean_dec(v_a_2300_);
lean_dec_ref(v_a_2299_);
lean_dec(v_a_2298_);
lean_dec_ref(v_a_2297_);
lean_dec(v_a_2296_);
return v_res_2306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run(lean_object* v_00_u03b1_2307_, lean_object* v_ctx_2308_, lean_object* v_target_2309_, lean_object* v_x_2310_, lean_object* v_a_2311_, lean_object* v_a_2312_, lean_object* v_a_2313_, lean_object* v_a_2314_, lean_object* v_a_2315_, lean_object* v_a_2316_, lean_object* v_a_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_){
_start:
{
lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; uint8_t v___x_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; 
v___x_2321_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2);
v___x_2322_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2);
v___x_2323_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__3));
v___x_2324_ = 0;
v___x_2325_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4);
v___x_2326_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_2326_, 0, v___x_2321_);
lean_ctor_set(v___x_2326_, 1, v___x_2322_);
lean_ctor_set(v___x_2326_, 2, v_target_2309_);
lean_ctor_set(v___x_2326_, 3, v___x_2323_);
lean_ctor_set(v___x_2326_, 4, v___x_2325_);
lean_ctor_set_uint8(v___x_2326_, sizeof(void*)*5, v___x_2324_);
v___x_2327_ = lean_st_mk_ref(v___x_2326_);
lean_inc(v_a_2319_);
lean_inc_ref(v_a_2318_);
lean_inc(v_a_2317_);
lean_inc_ref(v_a_2316_);
lean_inc(v_a_2315_);
lean_inc_ref(v_a_2314_);
lean_inc(v_a_2313_);
lean_inc_ref(v_a_2312_);
lean_inc(v_a_2311_);
lean_inc(v___x_2327_);
v___x_2328_ = lean_apply_12(v_x_2310_, v_ctx_2308_, v___x_2327_, v_a_2311_, v_a_2312_, v_a_2313_, v_a_2314_, v_a_2315_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, lean_box(0));
if (lean_obj_tag(v___x_2328_) == 0)
{
lean_object* v_a_2329_; lean_object* v___x_2331_; uint8_t v_isShared_2332_; uint8_t v_isSharedCheck_2338_; 
v_a_2329_ = lean_ctor_get(v___x_2328_, 0);
v_isSharedCheck_2338_ = !lean_is_exclusive(v___x_2328_);
if (v_isSharedCheck_2338_ == 0)
{
v___x_2331_ = v___x_2328_;
v_isShared_2332_ = v_isSharedCheck_2338_;
goto v_resetjp_2330_;
}
else
{
lean_inc(v_a_2329_);
lean_dec(v___x_2328_);
v___x_2331_ = lean_box(0);
v_isShared_2332_ = v_isSharedCheck_2338_;
goto v_resetjp_2330_;
}
v_resetjp_2330_:
{
lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2336_; 
v___x_2333_ = lean_st_ref_get(v___x_2327_);
lean_dec(v___x_2327_);
v___x_2334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2334_, 0, v_a_2329_);
lean_ctor_set(v___x_2334_, 1, v___x_2333_);
if (v_isShared_2332_ == 0)
{
lean_ctor_set(v___x_2331_, 0, v___x_2334_);
v___x_2336_ = v___x_2331_;
goto v_reusejp_2335_;
}
else
{
lean_object* v_reuseFailAlloc_2337_; 
v_reuseFailAlloc_2337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2337_, 0, v___x_2334_);
v___x_2336_ = v_reuseFailAlloc_2337_;
goto v_reusejp_2335_;
}
v_reusejp_2335_:
{
return v___x_2336_;
}
}
}
else
{
lean_object* v_a_2339_; lean_object* v___x_2341_; uint8_t v_isShared_2342_; uint8_t v_isSharedCheck_2346_; 
lean_dec(v___x_2327_);
v_a_2339_ = lean_ctor_get(v___x_2328_, 0);
v_isSharedCheck_2346_ = !lean_is_exclusive(v___x_2328_);
if (v_isSharedCheck_2346_ == 0)
{
v___x_2341_ = v___x_2328_;
v_isShared_2342_ = v_isSharedCheck_2346_;
goto v_resetjp_2340_;
}
else
{
lean_inc(v_a_2339_);
lean_dec(v___x_2328_);
v___x_2341_ = lean_box(0);
v_isShared_2342_ = v_isSharedCheck_2346_;
goto v_resetjp_2340_;
}
v_resetjp_2340_:
{
lean_object* v___x_2344_; 
if (v_isShared_2342_ == 0)
{
v___x_2344_ = v___x_2341_;
goto v_reusejp_2343_;
}
else
{
lean_object* v_reuseFailAlloc_2345_; 
v_reuseFailAlloc_2345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2345_, 0, v_a_2339_);
v___x_2344_ = v_reuseFailAlloc_2345_;
goto v_reusejp_2343_;
}
v_reusejp_2343_:
{
return v___x_2344_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___boxed(lean_object* v_00_u03b1_2347_, lean_object* v_ctx_2348_, lean_object* v_target_2349_, lean_object* v_x_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_, lean_object* v_a_2356_, lean_object* v_a_2357_, lean_object* v_a_2358_, lean_object* v_a_2359_, lean_object* v_a_2360_){
_start:
{
lean_object* v_res_2361_; 
v_res_2361_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run(v_00_u03b1_2347_, v_ctx_2348_, v_target_2349_, v_x_2350_, v_a_2351_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_, v_a_2358_, v_a_2359_);
lean_dec(v_a_2359_);
lean_dec_ref(v_a_2358_);
lean_dec(v_a_2357_);
lean_dec_ref(v_a_2356_);
lean_dec(v_a_2355_);
lean_dec_ref(v_a_2354_);
lean_dec(v_a_2353_);
lean_dec_ref(v_a_2352_);
lean_dec(v_a_2351_);
return v_res_2361_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27___redArg(lean_object* v_ctx_2362_, lean_object* v_target_2363_, lean_object* v_x_2364_, lean_object* v_a_2365_, lean_object* v_a_2366_, lean_object* v_a_2367_, lean_object* v_a_2368_, lean_object* v_a_2369_, lean_object* v_a_2370_, lean_object* v_a_2371_, lean_object* v_a_2372_, lean_object* v_a_2373_){
_start:
{
lean_object* v___x_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; uint8_t v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; 
v___x_2375_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2);
v___x_2376_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2);
v___x_2377_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__3));
v___x_2378_ = 0;
v___x_2379_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4);
v___x_2380_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_2380_, 0, v___x_2375_);
lean_ctor_set(v___x_2380_, 1, v___x_2376_);
lean_ctor_set(v___x_2380_, 2, v_target_2363_);
lean_ctor_set(v___x_2380_, 3, v___x_2377_);
lean_ctor_set(v___x_2380_, 4, v___x_2379_);
lean_ctor_set_uint8(v___x_2380_, sizeof(void*)*5, v___x_2378_);
v___x_2381_ = lean_st_mk_ref(v___x_2380_);
lean_inc(v_a_2373_);
lean_inc_ref(v_a_2372_);
lean_inc(v_a_2371_);
lean_inc_ref(v_a_2370_);
lean_inc(v_a_2369_);
lean_inc_ref(v_a_2368_);
lean_inc(v_a_2367_);
lean_inc_ref(v_a_2366_);
lean_inc(v_a_2365_);
lean_inc(v___x_2381_);
v___x_2382_ = lean_apply_12(v_x_2364_, v_ctx_2362_, v___x_2381_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_, v_a_2371_, v_a_2372_, v_a_2373_, lean_box(0));
if (lean_obj_tag(v___x_2382_) == 0)
{
lean_object* v_a_2383_; lean_object* v___x_2385_; uint8_t v_isShared_2386_; uint8_t v_isSharedCheck_2391_; 
v_a_2383_ = lean_ctor_get(v___x_2382_, 0);
v_isSharedCheck_2391_ = !lean_is_exclusive(v___x_2382_);
if (v_isSharedCheck_2391_ == 0)
{
v___x_2385_ = v___x_2382_;
v_isShared_2386_ = v_isSharedCheck_2391_;
goto v_resetjp_2384_;
}
else
{
lean_inc(v_a_2383_);
lean_dec(v___x_2382_);
v___x_2385_ = lean_box(0);
v_isShared_2386_ = v_isSharedCheck_2391_;
goto v_resetjp_2384_;
}
v_resetjp_2384_:
{
lean_object* v___x_2387_; lean_object* v___x_2389_; 
v___x_2387_ = lean_st_ref_get(v___x_2381_);
lean_dec(v___x_2381_);
lean_dec(v___x_2387_);
if (v_isShared_2386_ == 0)
{
v___x_2389_ = v___x_2385_;
goto v_reusejp_2388_;
}
else
{
lean_object* v_reuseFailAlloc_2390_; 
v_reuseFailAlloc_2390_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2390_, 0, v_a_2383_);
v___x_2389_ = v_reuseFailAlloc_2390_;
goto v_reusejp_2388_;
}
v_reusejp_2388_:
{
return v___x_2389_;
}
}
}
else
{
lean_dec(v___x_2381_);
return v___x_2382_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27___redArg___boxed(lean_object* v_ctx_2392_, lean_object* v_target_2393_, lean_object* v_x_2394_, lean_object* v_a_2395_, lean_object* v_a_2396_, lean_object* v_a_2397_, lean_object* v_a_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_, lean_object* v_a_2403_, lean_object* v_a_2404_){
_start:
{
lean_object* v_res_2405_; 
v_res_2405_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27___redArg(v_ctx_2392_, v_target_2393_, v_x_2394_, v_a_2395_, v_a_2396_, v_a_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_, v_a_2403_);
lean_dec(v_a_2403_);
lean_dec_ref(v_a_2402_);
lean_dec(v_a_2401_);
lean_dec_ref(v_a_2400_);
lean_dec(v_a_2399_);
lean_dec_ref(v_a_2398_);
lean_dec(v_a_2397_);
lean_dec_ref(v_a_2396_);
lean_dec(v_a_2395_);
return v_res_2405_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27(lean_object* v_00_u03b1_2406_, lean_object* v_ctx_2407_, lean_object* v_target_2408_, lean_object* v_x_2409_, lean_object* v_a_2410_, lean_object* v_a_2411_, lean_object* v_a_2412_, lean_object* v_a_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_){
_start:
{
lean_object* v___x_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; uint8_t v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; 
v___x_2420_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__2);
v___x_2421_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__2);
v___x_2422_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__3));
v___x_2423_ = 0;
v___x_2424_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__4);
v___x_2425_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_2425_, 0, v___x_2420_);
lean_ctor_set(v___x_2425_, 1, v___x_2421_);
lean_ctor_set(v___x_2425_, 2, v_target_2408_);
lean_ctor_set(v___x_2425_, 3, v___x_2422_);
lean_ctor_set(v___x_2425_, 4, v___x_2424_);
lean_ctor_set_uint8(v___x_2425_, sizeof(void*)*5, v___x_2423_);
v___x_2426_ = lean_st_mk_ref(v___x_2425_);
lean_inc(v_a_2418_);
lean_inc_ref(v_a_2417_);
lean_inc(v_a_2416_);
lean_inc_ref(v_a_2415_);
lean_inc(v_a_2414_);
lean_inc_ref(v_a_2413_);
lean_inc(v_a_2412_);
lean_inc_ref(v_a_2411_);
lean_inc(v_a_2410_);
lean_inc(v___x_2426_);
v___x_2427_ = lean_apply_12(v_x_2409_, v_ctx_2407_, v___x_2426_, v_a_2410_, v_a_2411_, v_a_2412_, v_a_2413_, v_a_2414_, v_a_2415_, v_a_2416_, v_a_2417_, v_a_2418_, lean_box(0));
if (lean_obj_tag(v___x_2427_) == 0)
{
lean_object* v_a_2428_; lean_object* v___x_2430_; uint8_t v_isShared_2431_; uint8_t v_isSharedCheck_2436_; 
v_a_2428_ = lean_ctor_get(v___x_2427_, 0);
v_isSharedCheck_2436_ = !lean_is_exclusive(v___x_2427_);
if (v_isSharedCheck_2436_ == 0)
{
v___x_2430_ = v___x_2427_;
v_isShared_2431_ = v_isSharedCheck_2436_;
goto v_resetjp_2429_;
}
else
{
lean_inc(v_a_2428_);
lean_dec(v___x_2427_);
v___x_2430_ = lean_box(0);
v_isShared_2431_ = v_isSharedCheck_2436_;
goto v_resetjp_2429_;
}
v_resetjp_2429_:
{
lean_object* v___x_2432_; lean_object* v___x_2434_; 
v___x_2432_ = lean_st_ref_get(v___x_2426_);
lean_dec(v___x_2426_);
lean_dec(v___x_2432_);
if (v_isShared_2431_ == 0)
{
v___x_2434_ = v___x_2430_;
goto v_reusejp_2433_;
}
else
{
lean_object* v_reuseFailAlloc_2435_; 
v_reuseFailAlloc_2435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2435_, 0, v_a_2428_);
v___x_2434_ = v_reuseFailAlloc_2435_;
goto v_reusejp_2433_;
}
v_reusejp_2433_:
{
return v___x_2434_;
}
}
}
else
{
lean_dec(v___x_2426_);
return v___x_2427_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27___boxed(lean_object* v_00_u03b1_2437_, lean_object* v_ctx_2438_, lean_object* v_target_2439_, lean_object* v_x_2440_, lean_object* v_a_2441_, lean_object* v_a_2442_, lean_object* v_a_2443_, lean_object* v_a_2444_, lean_object* v_a_2445_, lean_object* v_a_2446_, lean_object* v_a_2447_, lean_object* v_a_2448_, lean_object* v_a_2449_, lean_object* v_a_2450_){
_start:
{
lean_object* v_res_2451_; 
v_res_2451_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run_x27(v_00_u03b1_2437_, v_ctx_2438_, v_target_2439_, v_x_2440_, v_a_2441_, v_a_2442_, v_a_2443_, v_a_2444_, v_a_2445_, v_a_2446_, v_a_2447_, v_a_2448_, v_a_2449_);
lean_dec(v_a_2449_);
lean_dec_ref(v_a_2448_);
lean_dec(v_a_2447_);
lean_dec_ref(v_a_2446_);
lean_dec(v_a_2445_);
lean_dec_ref(v_a_2444_);
lean_dec(v_a_2443_);
lean_dec_ref(v_a_2442_);
lean_dec(v_a_2441_);
return v_res_2451_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__2(void){
_start:
{
lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; 
v___x_2454_ = l_Lean_Core_instMonadTraceCoreM;
v___x_2455_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2456_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___x_2455_, v___x_2454_);
return v___x_2456_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__3(void){
_start:
{
lean_object* v___x_2457_; lean_object* v___f_2458_; lean_object* v___x_2459_; 
v___x_2457_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__2);
v___f_2458_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___x_2459_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_2458_, v___x_2457_);
return v___x_2459_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__4(void){
_start:
{
lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; 
v___x_2460_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__3);
v___x_2461_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2462_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___x_2461_, v___x_2460_);
return v___x_2462_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__5(void){
_start:
{
lean_object* v___x_2463_; lean_object* v___f_2464_; lean_object* v___x_2465_; 
v___x_2463_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__4);
v___f_2464_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___x_2465_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_2464_, v___x_2463_);
return v___x_2465_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__6(void){
_start:
{
lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; 
v___x_2466_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__5, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__5);
v___x_2467_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2468_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___x_2467_, v___x_2466_);
return v___x_2468_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__7(void){
_start:
{
lean_object* v___x_2469_; lean_object* v___f_2470_; lean_object* v___x_2471_; 
v___x_2469_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__6, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__6);
v___f_2470_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___x_2471_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_2470_, v___x_2469_);
return v___x_2471_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__8(void){
_start:
{
lean_object* v___x_2472_; lean_object* v___f_2473_; lean_object* v___x_2474_; 
v___x_2472_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__7, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__7);
v___f_2473_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___x_2474_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_2473_, v___x_2472_);
return v___x_2474_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__9(void){
_start:
{
lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; 
v___x_2475_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__8, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__8);
v___x_2476_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2477_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___x_2476_, v___x_2475_);
return v___x_2477_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10(void){
_start:
{
lean_object* v___x_2478_; lean_object* v___f_2479_; lean_object* v___x_2480_; 
v___x_2478_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__9, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__9_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__9);
v___f_2479_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___x_2480_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_2479_, v___x_2478_);
return v___x_2480_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__13(void){
_start:
{
lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; 
v___x_2483_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_2484_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2485_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__12));
v___x_2486_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2485_, v___x_2484_, v___x_2483_);
return v___x_2486_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__14(void){
_start:
{
lean_object* v___x_2487_; lean_object* v___f_2488_; lean_object* v___f_2489_; lean_object* v___x_2490_; 
v___x_2487_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__13, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__13_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__13);
v___f_2488_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2489_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__11));
v___x_2490_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2489_, v___f_2488_, v___x_2487_);
return v___x_2490_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__15(void){
_start:
{
lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; 
v___x_2491_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__14, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__14_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__14);
v___x_2492_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2493_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__12));
v___x_2494_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2493_, v___x_2492_, v___x_2491_);
return v___x_2494_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__16(void){
_start:
{
lean_object* v___x_2495_; lean_object* v___f_2496_; lean_object* v___f_2497_; lean_object* v___x_2498_; 
v___x_2495_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__15, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__15_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__15);
v___f_2496_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2497_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__11));
v___x_2498_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2497_, v___f_2496_, v___x_2495_);
return v___x_2498_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__17(void){
_start:
{
lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; 
v___x_2499_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__16, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__16_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__16);
v___x_2500_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2501_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__12));
v___x_2502_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2501_, v___x_2500_, v___x_2499_);
return v___x_2502_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__18(void){
_start:
{
lean_object* v___x_2503_; lean_object* v___f_2504_; lean_object* v___f_2505_; lean_object* v___x_2506_; 
v___x_2503_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__17, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__17_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__17);
v___f_2504_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2505_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__11));
v___x_2506_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2505_, v___f_2504_, v___x_2503_);
return v___x_2506_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__19(void){
_start:
{
lean_object* v___x_2507_; lean_object* v___f_2508_; lean_object* v___f_2509_; lean_object* v___x_2510_; 
v___x_2507_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__18, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__18_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__18);
v___f_2508_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2509_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__11));
v___x_2510_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2509_, v___f_2508_, v___x_2507_);
return v___x_2510_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__20(void){
_start:
{
lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; 
v___x_2511_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__19, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__19_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__19);
v___x_2512_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2513_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__12));
v___x_2514_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2513_, v___x_2512_, v___x_2511_);
return v___x_2514_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21(void){
_start:
{
lean_object* v___x_2515_; lean_object* v___f_2516_; lean_object* v___f_2517_; lean_object* v___x_2518_; 
v___x_2515_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__20, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__20_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__20);
v___f_2516_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2517_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__11));
v___x_2518_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2517_, v___f_2516_, v___x_2515_);
return v___x_2518_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28(void){
_start:
{
lean_object* v_cls_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; 
v_cls_2529_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_2530_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__27));
v___x_2531_ = l_Lean_Name_append(v___x_2530_, v_cls_2529_);
return v___x_2531_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__29(void){
_start:
{
lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___f_2534_; 
v___x_2532_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___x_2533_ = l_Lean_Meta_instAddMessageContextMetaM;
v___f_2534_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2534_, 0, v___x_2533_);
lean_closure_set(v___f_2534_, 1, v___x_2532_);
return v___f_2534_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__30(void){
_start:
{
lean_object* v___f_2535_; lean_object* v___f_2536_; lean_object* v___f_2537_; 
v___f_2535_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2536_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__29, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__29_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__29);
v___f_2537_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2537_, 0, v___f_2536_);
lean_closure_set(v___f_2537_, 1, v___f_2535_);
return v___f_2537_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__31(void){
_start:
{
lean_object* v___x_2538_; lean_object* v___f_2539_; lean_object* v___f_2540_; 
v___x_2538_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___f_2539_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__30, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__30_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__30);
v___f_2540_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2540_, 0, v___f_2539_);
lean_closure_set(v___f_2540_, 1, v___x_2538_);
return v___f_2540_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__32(void){
_start:
{
lean_object* v___f_2541_; lean_object* v___f_2542_; lean_object* v___f_2543_; 
v___f_2541_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2542_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__31, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__31_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__31);
v___f_2543_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2543_, 0, v___f_2542_);
lean_closure_set(v___f_2543_, 1, v___f_2541_);
return v___f_2543_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__33(void){
_start:
{
lean_object* v___f_2544_; lean_object* v___f_2545_; lean_object* v___f_2546_; 
v___f_2544_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2545_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__32, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__32_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__32);
v___f_2546_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2546_, 0, v___f_2545_);
lean_closure_set(v___f_2546_, 1, v___f_2544_);
return v___f_2546_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__34(void){
_start:
{
lean_object* v___x_2547_; lean_object* v___f_2548_; lean_object* v___f_2549_; 
v___x_2547_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__1));
v___f_2548_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__33, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__33_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__33);
v___f_2549_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2549_, 0, v___f_2548_);
lean_closure_set(v___f_2549_, 1, v___x_2547_);
return v___f_2549_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35(void){
_start:
{
lean_object* v___f_2550_; lean_object* v___f_2551_; lean_object* v___f_2552_; 
v___f_2550_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__0));
v___f_2551_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__34, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__34_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__34);
v___f_2552_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2552_, 0, v___f_2551_);
lean_closure_set(v___f_2552_, 1, v___f_2550_);
return v___f_2552_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__37(void){
_start:
{
lean_object* v___x_2554_; lean_object* v___x_2555_; 
v___x_2554_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__36));
v___x_2555_ = l_Lean_stringToMessageData(v___x_2554_);
return v___x_2555_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp(lean_object* v_hyp_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_, lean_object* v_a_2564_, lean_object* v_a_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_){
_start:
{
lean_object* v___y_2570_; lean_object* v___x_2589_; lean_object* v_toApplicative_2590_; lean_object* v_toFunctor_2591_; lean_object* v_toSeq_2592_; lean_object* v_toSeqLeft_2593_; lean_object* v_toSeqRight_2594_; lean_object* v___f_2595_; lean_object* v___f_2596_; lean_object* v___f_2597_; lean_object* v___f_2598_; lean_object* v___x_2599_; lean_object* v___f_2600_; lean_object* v___f_2601_; lean_object* v___f_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v_toApplicative_2606_; lean_object* v___x_2608_; uint8_t v_isShared_2609_; uint8_t v_isSharedCheck_2657_; 
v___x_2589_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3);
v_toApplicative_2590_ = lean_ctor_get(v___x_2589_, 0);
v_toFunctor_2591_ = lean_ctor_get(v_toApplicative_2590_, 0);
v_toSeq_2592_ = lean_ctor_get(v_toApplicative_2590_, 2);
v_toSeqLeft_2593_ = lean_ctor_get(v_toApplicative_2590_, 3);
v_toSeqRight_2594_ = lean_ctor_get(v_toApplicative_2590_, 4);
v___f_2595_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__4));
v___f_2596_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__5));
lean_inc_ref_n(v_toFunctor_2591_, 2);
v___f_2597_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2597_, 0, v_toFunctor_2591_);
v___f_2598_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2598_, 0, v_toFunctor_2591_);
v___x_2599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2599_, 0, v___f_2597_);
lean_ctor_set(v___x_2599_, 1, v___f_2598_);
lean_inc(v_toSeqRight_2594_);
v___f_2600_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2600_, 0, v_toSeqRight_2594_);
lean_inc(v_toSeqLeft_2593_);
v___f_2601_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2601_, 0, v_toSeqLeft_2593_);
lean_inc(v_toSeq_2592_);
v___f_2602_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2602_, 0, v_toSeq_2592_);
v___x_2603_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2603_, 0, v___x_2599_);
lean_ctor_set(v___x_2603_, 1, v___f_2595_);
lean_ctor_set(v___x_2603_, 2, v___f_2602_);
lean_ctor_set(v___x_2603_, 3, v___f_2601_);
lean_ctor_set(v___x_2603_, 4, v___f_2600_);
v___x_2604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2604_, 0, v___x_2603_);
lean_ctor_set(v___x_2604_, 1, v___f_2596_);
v___x_2605_ = l_StateRefT_x27_instMonad___redArg(v___x_2604_);
v_toApplicative_2606_ = lean_ctor_get(v___x_2605_, 0);
v_isSharedCheck_2657_ = !lean_is_exclusive(v___x_2605_);
if (v_isSharedCheck_2657_ == 0)
{
lean_object* v_unused_2658_; 
v_unused_2658_ = lean_ctor_get(v___x_2605_, 1);
lean_dec(v_unused_2658_);
v___x_2608_ = v___x_2605_;
v_isShared_2609_ = v_isSharedCheck_2657_;
goto v_resetjp_2607_;
}
else
{
lean_inc(v_toApplicative_2606_);
lean_dec(v___x_2605_);
v___x_2608_ = lean_box(0);
v_isShared_2609_ = v_isSharedCheck_2657_;
goto v_resetjp_2607_;
}
v___jp_2569_:
{
lean_object* v___x_2571_; lean_object* v_caches_2572_; lean_object* v_typeAnalysis_2573_; lean_object* v_target_2574_; lean_object* v_hypotheses_2575_; uint8_t v_didChange_2576_; lean_object* v_eprBvProblem_2577_; lean_object* v___x_2579_; uint8_t v_isShared_2580_; uint8_t v_isSharedCheck_2588_; 
v___x_2571_ = lean_st_ref_take(v___y_2570_);
v_caches_2572_ = lean_ctor_get(v___x_2571_, 0);
v_typeAnalysis_2573_ = lean_ctor_get(v___x_2571_, 1);
v_target_2574_ = lean_ctor_get(v___x_2571_, 2);
v_hypotheses_2575_ = lean_ctor_get(v___x_2571_, 3);
v_didChange_2576_ = lean_ctor_get_uint8(v___x_2571_, sizeof(void*)*5);
v_eprBvProblem_2577_ = lean_ctor_get(v___x_2571_, 4);
v_isSharedCheck_2588_ = !lean_is_exclusive(v___x_2571_);
if (v_isSharedCheck_2588_ == 0)
{
v___x_2579_ = v___x_2571_;
v_isShared_2580_ = v_isSharedCheck_2588_;
goto v_resetjp_2578_;
}
else
{
lean_inc(v_eprBvProblem_2577_);
lean_inc(v_hypotheses_2575_);
lean_inc(v_target_2574_);
lean_inc(v_typeAnalysis_2573_);
lean_inc(v_caches_2572_);
lean_dec(v___x_2571_);
v___x_2579_ = lean_box(0);
v_isShared_2580_ = v_isSharedCheck_2588_;
goto v_resetjp_2578_;
}
v_resetjp_2578_:
{
lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2584_; 
v___x_2581_ = lean_box(0);
v___x_2582_ = lean_array_push(v_hypotheses_2575_, v_hyp_2556_);
if (v_isShared_2580_ == 0)
{
lean_ctor_set(v___x_2579_, 3, v___x_2582_);
v___x_2584_ = v___x_2579_;
goto v_reusejp_2583_;
}
else
{
lean_object* v_reuseFailAlloc_2587_; 
v_reuseFailAlloc_2587_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2587_, 0, v_caches_2572_);
lean_ctor_set(v_reuseFailAlloc_2587_, 1, v_typeAnalysis_2573_);
lean_ctor_set(v_reuseFailAlloc_2587_, 2, v_target_2574_);
lean_ctor_set(v_reuseFailAlloc_2587_, 3, v___x_2582_);
lean_ctor_set(v_reuseFailAlloc_2587_, 4, v_eprBvProblem_2577_);
lean_ctor_set_uint8(v_reuseFailAlloc_2587_, sizeof(void*)*5, v_didChange_2576_);
v___x_2584_ = v_reuseFailAlloc_2587_;
goto v_reusejp_2583_;
}
v_reusejp_2583_:
{
lean_object* v___x_2585_; lean_object* v___x_2586_; 
v___x_2585_ = lean_st_ref_put(v___y_2570_, v___x_2584_);
v___x_2586_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2586_, 0, v___x_2581_);
return v___x_2586_;
}
}
}
v_resetjp_2607_:
{
lean_object* v_toFunctor_2610_; lean_object* v_toSeq_2611_; lean_object* v_toSeqLeft_2612_; lean_object* v_toSeqRight_2613_; lean_object* v___x_2615_; uint8_t v_isShared_2616_; uint8_t v_isSharedCheck_2655_; 
v_toFunctor_2610_ = lean_ctor_get(v_toApplicative_2606_, 0);
v_toSeq_2611_ = lean_ctor_get(v_toApplicative_2606_, 2);
v_toSeqLeft_2612_ = lean_ctor_get(v_toApplicative_2606_, 3);
v_toSeqRight_2613_ = lean_ctor_get(v_toApplicative_2606_, 4);
v_isSharedCheck_2655_ = !lean_is_exclusive(v_toApplicative_2606_);
if (v_isSharedCheck_2655_ == 0)
{
lean_object* v_unused_2656_; 
v_unused_2656_ = lean_ctor_get(v_toApplicative_2606_, 1);
lean_dec(v_unused_2656_);
v___x_2615_ = v_toApplicative_2606_;
v_isShared_2616_ = v_isSharedCheck_2655_;
goto v_resetjp_2614_;
}
else
{
lean_inc(v_toSeqRight_2613_);
lean_inc(v_toSeqLeft_2612_);
lean_inc(v_toSeq_2611_);
lean_inc(v_toFunctor_2610_);
lean_dec(v_toApplicative_2606_);
v___x_2615_ = lean_box(0);
v_isShared_2616_ = v_isSharedCheck_2655_;
goto v_resetjp_2614_;
}
v_resetjp_2614_:
{
lean_object* v___f_2617_; lean_object* v___f_2618_; lean_object* v___f_2619_; lean_object* v___f_2620_; lean_object* v___x_2621_; lean_object* v___f_2622_; lean_object* v___f_2623_; lean_object* v___f_2624_; lean_object* v___x_2626_; 
v___f_2617_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__6));
v___f_2618_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__7));
lean_inc_ref(v_toFunctor_2610_);
v___f_2619_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2619_, 0, v_toFunctor_2610_);
v___f_2620_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2620_, 0, v_toFunctor_2610_);
v___x_2621_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2621_, 0, v___f_2619_);
lean_ctor_set(v___x_2621_, 1, v___f_2620_);
v___f_2622_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2622_, 0, v_toSeqRight_2613_);
v___f_2623_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2623_, 0, v_toSeqLeft_2612_);
v___f_2624_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2624_, 0, v_toSeq_2611_);
if (v_isShared_2616_ == 0)
{
lean_ctor_set(v___x_2615_, 4, v___f_2622_);
lean_ctor_set(v___x_2615_, 3, v___f_2623_);
lean_ctor_set(v___x_2615_, 2, v___f_2624_);
lean_ctor_set(v___x_2615_, 1, v___f_2617_);
lean_ctor_set(v___x_2615_, 0, v___x_2621_);
v___x_2626_ = v___x_2615_;
goto v_reusejp_2625_;
}
else
{
lean_object* v_reuseFailAlloc_2654_; 
v_reuseFailAlloc_2654_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2654_, 0, v___x_2621_);
lean_ctor_set(v_reuseFailAlloc_2654_, 1, v___f_2617_);
lean_ctor_set(v_reuseFailAlloc_2654_, 2, v___f_2624_);
lean_ctor_set(v_reuseFailAlloc_2654_, 3, v___f_2623_);
lean_ctor_set(v_reuseFailAlloc_2654_, 4, v___f_2622_);
v___x_2626_ = v_reuseFailAlloc_2654_;
goto v_reusejp_2625_;
}
v_reusejp_2625_:
{
lean_object* v___x_2628_; 
if (v_isShared_2609_ == 0)
{
lean_ctor_set(v___x_2608_, 1, v___f_2618_);
lean_ctor_set(v___x_2608_, 0, v___x_2626_);
v___x_2628_ = v___x_2608_;
goto v_reusejp_2627_;
}
else
{
lean_object* v_reuseFailAlloc_2653_; 
v_reuseFailAlloc_2653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2653_, 0, v___x_2626_);
lean_ctor_set(v_reuseFailAlloc_2653_, 1, v___f_2618_);
v___x_2628_ = v_reuseFailAlloc_2653_;
goto v_reusejp_2627_;
}
v_reusejp_2627_:
{
lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v_toCold_2638_; lean_object* v_options_2639_; uint8_t v_hasTrace_2640_; 
v___x_2629_ = l_StateRefT_x27_instMonad___redArg(v___x_2628_);
v___x_2630_ = l_ReaderT_instMonad___redArg(v___x_2629_);
v___x_2631_ = l_StateRefT_x27_instMonad___redArg(v___x_2630_);
v___x_2632_ = l_ReaderT_instMonad___redArg(v___x_2631_);
v___x_2633_ = l_ReaderT_instMonad___redArg(v___x_2632_);
v___x_2634_ = l_StateRefT_x27_instMonad___redArg(v___x_2633_);
v___x_2635_ = l_ReaderT_instMonad___redArg(v___x_2634_);
v___x_2636_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10);
v___x_2637_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21);
v_toCold_2638_ = lean_ctor_get(v_a_2566_, 0);
v_options_2639_ = lean_ctor_get(v_toCold_2638_, 2);
v_hasTrace_2640_ = lean_ctor_get_uint8(v_options_2639_, sizeof(void*)*1);
if (v_hasTrace_2640_ == 0)
{
lean_dec_ref(v___x_2635_);
v___y_2570_ = v_a_2558_;
goto v___jp_2569_;
}
else
{
lean_object* v_toMonadRef_2641_; lean_object* v_inheritedTraceOptions_2642_; lean_object* v_cls_2643_; lean_object* v___x_2644_; uint8_t v___x_2645_; 
v_toMonadRef_2641_ = lean_ctor_get(v___x_2637_, 0);
v_inheritedTraceOptions_2642_ = lean_ctor_get(v_toCold_2638_, 11);
v_cls_2643_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_2644_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_2645_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2642_, v_options_2639_, v___x_2644_);
if (v___x_2645_ == 0)
{
lean_dec_ref(v___x_2635_);
v___y_2570_ = v_a_2558_;
goto v___jp_2569_;
}
else
{
lean_object* v_type_2646_; lean_object* v___f_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_5425__overap_2651_; lean_object* v___x_2652_; 
v_type_2646_ = lean_ctor_get(v_hyp_2556_, 1);
v___f_2647_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35);
v___x_2648_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__37, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__37_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__37);
lean_inc_ref(v_type_2646_);
v___x_2649_ = l_Lean_MessageData_ofExpr(v_type_2646_);
v___x_2650_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2650_, 0, v___x_2648_);
lean_ctor_set(v___x_2650_, 1, v___x_2649_);
lean_inc_ref(v_toMonadRef_2641_);
v___x_5425__overap_2651_ = l_Lean_addTrace___redArg(v___x_2635_, v___x_2636_, v_toMonadRef_2641_, v___f_2647_, v_cls_2643_, v___x_2650_);
lean_inc(v_a_2567_);
lean_inc_ref(v_a_2566_);
lean_inc(v_a_2565_);
lean_inc_ref(v_a_2564_);
lean_inc(v_a_2563_);
lean_inc_ref(v_a_2562_);
lean_inc(v_a_2561_);
lean_inc_ref(v_a_2560_);
lean_inc(v_a_2559_);
lean_inc(v_a_2558_);
lean_inc_ref(v_a_2557_);
v___x_2652_ = lean_apply_12(v___x_5425__overap_2651_, v_a_2557_, v_a_2558_, v_a_2559_, v_a_2560_, v_a_2561_, v_a_2562_, v_a_2563_, v_a_2564_, v_a_2565_, v_a_2566_, v_a_2567_, lean_box(0));
if (lean_obj_tag(v___x_2652_) == 0)
{
lean_dec_ref_known(v___x_2652_, 1);
v___y_2570_ = v_a_2558_;
goto v___jp_2569_;
}
else
{
lean_dec_ref(v_hyp_2556_);
return v___x_2652_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___boxed(lean_object* v_hyp_2659_, lean_object* v_a_2660_, lean_object* v_a_2661_, lean_object* v_a_2662_, lean_object* v_a_2663_, lean_object* v_a_2664_, lean_object* v_a_2665_, lean_object* v_a_2666_, lean_object* v_a_2667_, lean_object* v_a_2668_, lean_object* v_a_2669_, lean_object* v_a_2670_, lean_object* v_a_2671_){
_start:
{
lean_object* v_res_2672_; 
v_res_2672_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp(v_hyp_2659_, v_a_2660_, v_a_2661_, v_a_2662_, v_a_2663_, v_a_2664_, v_a_2665_, v_a_2666_, v_a_2667_, v_a_2668_, v_a_2669_, v_a_2670_);
lean_dec(v_a_2670_);
lean_dec_ref(v_a_2669_);
lean_dec(v_a_2668_);
lean_dec_ref(v_a_2667_);
lean_dec(v_a_2666_);
lean_dec_ref(v_a_2665_);
lean_dec(v_a_2664_);
lean_dec_ref(v_a_2663_);
lean_dec(v_a_2662_);
lean_dec(v_a_2661_);
lean_dec_ref(v_a_2660_);
return v_res_2672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps___lam__0(lean_object* v___x_2673_, lean_object* v___x_2674_, lean_object* v_toMonadRef_2675_, lean_object* v___f_2676_, lean_object* v_x_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_){
_start:
{
lean_object* v_toCold_2694_; lean_object* v_options_2695_; uint8_t v_hasTrace_2696_; 
v_toCold_2694_ = lean_ctor_get(v___y_2688_, 0);
v_options_2695_ = lean_ctor_get(v_toCold_2694_, 2);
v_hasTrace_2696_ = lean_ctor_get_uint8(v_options_2695_, sizeof(void*)*1);
if (v_hasTrace_2696_ == 0)
{
lean_dec_ref(v___y_2678_);
lean_dec(v___f_2676_);
lean_dec_ref(v_toMonadRef_2675_);
lean_dec_ref(v___x_2674_);
lean_dec_ref(v___x_2673_);
goto v___jp_2691_;
}
else
{
lean_object* v_inheritedTraceOptions_2697_; lean_object* v_cls_2698_; lean_object* v___x_2699_; uint8_t v___x_2700_; 
v_inheritedTraceOptions_2697_ = lean_ctor_get(v_toCold_2694_, 11);
v_cls_2698_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_2699_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_2700_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2697_, v_options_2695_, v___x_2699_);
if (v___x_2700_ == 0)
{
lean_dec_ref(v___y_2678_);
lean_dec(v___f_2676_);
lean_dec_ref(v_toMonadRef_2675_);
lean_dec_ref(v___x_2674_);
lean_dec_ref(v___x_2673_);
goto v___jp_2691_;
}
else
{
lean_object* v_type_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_6420__overap_2705_; lean_object* v___x_2706_; 
v_type_2701_ = lean_ctor_get(v___y_2678_, 1);
lean_inc_ref(v_type_2701_);
lean_dec_ref(v___y_2678_);
v___x_2702_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__37, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__37_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__37);
v___x_2703_ = l_Lean_MessageData_ofExpr(v_type_2701_);
v___x_2704_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2704_, 0, v___x_2702_);
lean_ctor_set(v___x_2704_, 1, v___x_2703_);
v___x_6420__overap_2705_ = l_Lean_addTrace___redArg(v___x_2673_, v___x_2674_, v_toMonadRef_2675_, v___f_2676_, v_cls_2698_, v___x_2704_);
lean_inc(v___y_2689_);
lean_inc_ref(v___y_2688_);
lean_inc(v___y_2687_);
lean_inc_ref(v___y_2686_);
lean_inc(v___y_2685_);
lean_inc_ref(v___y_2684_);
lean_inc(v___y_2683_);
lean_inc_ref(v___y_2682_);
lean_inc(v___y_2681_);
lean_inc(v___y_2680_);
lean_inc_ref(v___y_2679_);
v___x_2706_ = lean_apply_12(v___x_6420__overap_2705_, v___y_2679_, v___y_2680_, v___y_2681_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_, v___y_2686_, v___y_2687_, v___y_2688_, v___y_2689_, lean_box(0));
return v___x_2706_;
}
}
v___jp_2691_:
{
lean_object* v___x_2692_; lean_object* v___x_2693_; 
v___x_2692_ = lean_box(0);
v___x_2693_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2693_, 0, v___x_2692_);
return v___x_2693_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps___lam__0___boxed(lean_object** _args){
lean_object* v___x_2707_ = _args[0];
lean_object* v___x_2708_ = _args[1];
lean_object* v_toMonadRef_2709_ = _args[2];
lean_object* v___f_2710_ = _args[3];
lean_object* v_x_2711_ = _args[4];
lean_object* v___y_2712_ = _args[5];
lean_object* v___y_2713_ = _args[6];
lean_object* v___y_2714_ = _args[7];
lean_object* v___y_2715_ = _args[8];
lean_object* v___y_2716_ = _args[9];
lean_object* v___y_2717_ = _args[10];
lean_object* v___y_2718_ = _args[11];
lean_object* v___y_2719_ = _args[12];
lean_object* v___y_2720_ = _args[13];
lean_object* v___y_2721_ = _args[14];
lean_object* v___y_2722_ = _args[15];
lean_object* v___y_2723_ = _args[16];
lean_object* v___y_2724_ = _args[17];
_start:
{
lean_object* v_res_2725_; 
v_res_2725_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps___lam__0(v___x_2707_, v___x_2708_, v_toMonadRef_2709_, v___f_2710_, v_x_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_);
lean_dec(v___y_2723_);
lean_dec_ref(v___y_2722_);
lean_dec(v___y_2721_);
lean_dec_ref(v___y_2720_);
lean_dec(v___y_2719_);
lean_dec_ref(v___y_2718_);
lean_dec(v___y_2717_);
lean_dec_ref(v___y_2716_);
lean_dec(v___y_2715_);
lean_dec(v___y_2714_);
lean_dec_ref(v___y_2713_);
return v_res_2725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps(lean_object* v_hyps_2726_, lean_object* v_a_2727_, lean_object* v_a_2728_, lean_object* v_a_2729_, lean_object* v_a_2730_, lean_object* v_a_2731_, lean_object* v_a_2732_, lean_object* v_a_2733_, lean_object* v_a_2734_, lean_object* v_a_2735_, lean_object* v_a_2736_, lean_object* v_a_2737_){
_start:
{
lean_object* v___x_2758_; lean_object* v_toApplicative_2759_; lean_object* v_toFunctor_2760_; lean_object* v_toSeq_2761_; lean_object* v_toSeqLeft_2762_; lean_object* v_toSeqRight_2763_; lean_object* v___f_2764_; lean_object* v___f_2765_; lean_object* v___f_2766_; lean_object* v___f_2767_; lean_object* v___x_2768_; lean_object* v___f_2769_; lean_object* v___f_2770_; lean_object* v___f_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v_toApplicative_2775_; lean_object* v___x_2777_; uint8_t v_isShared_2778_; uint8_t v_isSharedCheck_2822_; 
v___x_2758_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3);
v_toApplicative_2759_ = lean_ctor_get(v___x_2758_, 0);
v_toFunctor_2760_ = lean_ctor_get(v_toApplicative_2759_, 0);
v_toSeq_2761_ = lean_ctor_get(v_toApplicative_2759_, 2);
v_toSeqLeft_2762_ = lean_ctor_get(v_toApplicative_2759_, 3);
v_toSeqRight_2763_ = lean_ctor_get(v_toApplicative_2759_, 4);
v___f_2764_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__4));
v___f_2765_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__5));
lean_inc_ref_n(v_toFunctor_2760_, 2);
v___f_2766_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2766_, 0, v_toFunctor_2760_);
v___f_2767_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2767_, 0, v_toFunctor_2760_);
v___x_2768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2768_, 0, v___f_2766_);
lean_ctor_set(v___x_2768_, 1, v___f_2767_);
lean_inc(v_toSeqRight_2763_);
v___f_2769_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2769_, 0, v_toSeqRight_2763_);
lean_inc(v_toSeqLeft_2762_);
v___f_2770_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2770_, 0, v_toSeqLeft_2762_);
lean_inc(v_toSeq_2761_);
v___f_2771_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2771_, 0, v_toSeq_2761_);
v___x_2772_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2772_, 0, v___x_2768_);
lean_ctor_set(v___x_2772_, 1, v___f_2764_);
lean_ctor_set(v___x_2772_, 2, v___f_2771_);
lean_ctor_set(v___x_2772_, 3, v___f_2770_);
lean_ctor_set(v___x_2772_, 4, v___f_2769_);
v___x_2773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2773_, 0, v___x_2772_);
lean_ctor_set(v___x_2773_, 1, v___f_2765_);
v___x_2774_ = l_StateRefT_x27_instMonad___redArg(v___x_2773_);
v_toApplicative_2775_ = lean_ctor_get(v___x_2774_, 0);
v_isSharedCheck_2822_ = !lean_is_exclusive(v___x_2774_);
if (v_isSharedCheck_2822_ == 0)
{
lean_object* v_unused_2823_; 
v_unused_2823_ = lean_ctor_get(v___x_2774_, 1);
lean_dec(v_unused_2823_);
v___x_2777_ = v___x_2774_;
v_isShared_2778_ = v_isSharedCheck_2822_;
goto v_resetjp_2776_;
}
else
{
lean_inc(v_toApplicative_2775_);
lean_dec(v___x_2774_);
v___x_2777_ = lean_box(0);
v_isShared_2778_ = v_isSharedCheck_2822_;
goto v_resetjp_2776_;
}
v___jp_2739_:
{
lean_object* v___x_2740_; lean_object* v_caches_2741_; lean_object* v_typeAnalysis_2742_; lean_object* v_target_2743_; lean_object* v_hypotheses_2744_; uint8_t v_didChange_2745_; lean_object* v_eprBvProblem_2746_; lean_object* v___x_2748_; uint8_t v_isShared_2749_; uint8_t v_isSharedCheck_2757_; 
v___x_2740_ = lean_st_ref_take(v_a_2728_);
v_caches_2741_ = lean_ctor_get(v___x_2740_, 0);
v_typeAnalysis_2742_ = lean_ctor_get(v___x_2740_, 1);
v_target_2743_ = lean_ctor_get(v___x_2740_, 2);
v_hypotheses_2744_ = lean_ctor_get(v___x_2740_, 3);
v_didChange_2745_ = lean_ctor_get_uint8(v___x_2740_, sizeof(void*)*5);
v_eprBvProblem_2746_ = lean_ctor_get(v___x_2740_, 4);
v_isSharedCheck_2757_ = !lean_is_exclusive(v___x_2740_);
if (v_isSharedCheck_2757_ == 0)
{
v___x_2748_ = v___x_2740_;
v_isShared_2749_ = v_isSharedCheck_2757_;
goto v_resetjp_2747_;
}
else
{
lean_inc(v_eprBvProblem_2746_);
lean_inc(v_hypotheses_2744_);
lean_inc(v_target_2743_);
lean_inc(v_typeAnalysis_2742_);
lean_inc(v_caches_2741_);
lean_dec(v___x_2740_);
v___x_2748_ = lean_box(0);
v_isShared_2749_ = v_isSharedCheck_2757_;
goto v_resetjp_2747_;
}
v_resetjp_2747_:
{
lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_2753_; 
v___x_2750_ = lean_box(0);
v___x_2751_ = l_Array_append___redArg(v_hypotheses_2744_, v_hyps_2726_);
lean_dec_ref(v_hyps_2726_);
if (v_isShared_2749_ == 0)
{
lean_ctor_set(v___x_2748_, 3, v___x_2751_);
v___x_2753_ = v___x_2748_;
goto v_reusejp_2752_;
}
else
{
lean_object* v_reuseFailAlloc_2756_; 
v_reuseFailAlloc_2756_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2756_, 0, v_caches_2741_);
lean_ctor_set(v_reuseFailAlloc_2756_, 1, v_typeAnalysis_2742_);
lean_ctor_set(v_reuseFailAlloc_2756_, 2, v_target_2743_);
lean_ctor_set(v_reuseFailAlloc_2756_, 3, v___x_2751_);
lean_ctor_set(v_reuseFailAlloc_2756_, 4, v_eprBvProblem_2746_);
lean_ctor_set_uint8(v_reuseFailAlloc_2756_, sizeof(void*)*5, v_didChange_2745_);
v___x_2753_ = v_reuseFailAlloc_2756_;
goto v_reusejp_2752_;
}
v_reusejp_2752_:
{
lean_object* v___x_2754_; lean_object* v___x_2755_; 
v___x_2754_ = lean_st_ref_put(v_a_2728_, v___x_2753_);
v___x_2755_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2755_, 0, v___x_2750_);
return v___x_2755_;
}
}
}
v_resetjp_2776_:
{
lean_object* v_toFunctor_2779_; lean_object* v_toSeq_2780_; lean_object* v_toSeqLeft_2781_; lean_object* v_toSeqRight_2782_; lean_object* v___x_2784_; uint8_t v_isShared_2785_; uint8_t v_isSharedCheck_2820_; 
v_toFunctor_2779_ = lean_ctor_get(v_toApplicative_2775_, 0);
v_toSeq_2780_ = lean_ctor_get(v_toApplicative_2775_, 2);
v_toSeqLeft_2781_ = lean_ctor_get(v_toApplicative_2775_, 3);
v_toSeqRight_2782_ = lean_ctor_get(v_toApplicative_2775_, 4);
v_isSharedCheck_2820_ = !lean_is_exclusive(v_toApplicative_2775_);
if (v_isSharedCheck_2820_ == 0)
{
lean_object* v_unused_2821_; 
v_unused_2821_ = lean_ctor_get(v_toApplicative_2775_, 1);
lean_dec(v_unused_2821_);
v___x_2784_ = v_toApplicative_2775_;
v_isShared_2785_ = v_isSharedCheck_2820_;
goto v_resetjp_2783_;
}
else
{
lean_inc(v_toSeqRight_2782_);
lean_inc(v_toSeqLeft_2781_);
lean_inc(v_toSeq_2780_);
lean_inc(v_toFunctor_2779_);
lean_dec(v_toApplicative_2775_);
v___x_2784_ = lean_box(0);
v_isShared_2785_ = v_isSharedCheck_2820_;
goto v_resetjp_2783_;
}
v_resetjp_2783_:
{
lean_object* v___f_2786_; lean_object* v___f_2787_; lean_object* v___f_2788_; lean_object* v___f_2789_; lean_object* v___x_2790_; lean_object* v___f_2791_; lean_object* v___f_2792_; lean_object* v___f_2793_; lean_object* v___x_2795_; 
v___f_2786_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__6));
v___f_2787_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__7));
lean_inc_ref(v_toFunctor_2779_);
v___f_2788_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2788_, 0, v_toFunctor_2779_);
v___f_2789_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2789_, 0, v_toFunctor_2779_);
v___x_2790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2790_, 0, v___f_2788_);
lean_ctor_set(v___x_2790_, 1, v___f_2789_);
v___f_2791_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2791_, 0, v_toSeqRight_2782_);
v___f_2792_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2792_, 0, v_toSeqLeft_2781_);
v___f_2793_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2793_, 0, v_toSeq_2780_);
if (v_isShared_2785_ == 0)
{
lean_ctor_set(v___x_2784_, 4, v___f_2791_);
lean_ctor_set(v___x_2784_, 3, v___f_2792_);
lean_ctor_set(v___x_2784_, 2, v___f_2793_);
lean_ctor_set(v___x_2784_, 1, v___f_2786_);
lean_ctor_set(v___x_2784_, 0, v___x_2790_);
v___x_2795_ = v___x_2784_;
goto v_reusejp_2794_;
}
else
{
lean_object* v_reuseFailAlloc_2819_; 
v_reuseFailAlloc_2819_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2819_, 0, v___x_2790_);
lean_ctor_set(v_reuseFailAlloc_2819_, 1, v___f_2786_);
lean_ctor_set(v_reuseFailAlloc_2819_, 2, v___f_2793_);
lean_ctor_set(v_reuseFailAlloc_2819_, 3, v___f_2792_);
lean_ctor_set(v_reuseFailAlloc_2819_, 4, v___f_2791_);
v___x_2795_ = v_reuseFailAlloc_2819_;
goto v_reusejp_2794_;
}
v_reusejp_2794_:
{
lean_object* v___x_2797_; 
if (v_isShared_2778_ == 0)
{
lean_ctor_set(v___x_2777_, 1, v___f_2787_);
lean_ctor_set(v___x_2777_, 0, v___x_2795_);
v___x_2797_ = v___x_2777_;
goto v_reusejp_2796_;
}
else
{
lean_object* v_reuseFailAlloc_2818_; 
v_reuseFailAlloc_2818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2818_, 0, v___x_2795_);
lean_ctor_set(v_reuseFailAlloc_2818_, 1, v___f_2787_);
v___x_2797_ = v_reuseFailAlloc_2818_;
goto v_reusejp_2796_;
}
v_reusejp_2796_:
{
lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v_toMonadRef_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; uint8_t v___x_2810_; 
v___x_2798_ = l_StateRefT_x27_instMonad___redArg(v___x_2797_);
v___x_2799_ = l_ReaderT_instMonad___redArg(v___x_2798_);
v___x_2800_ = l_StateRefT_x27_instMonad___redArg(v___x_2799_);
v___x_2801_ = l_ReaderT_instMonad___redArg(v___x_2800_);
v___x_2802_ = l_ReaderT_instMonad___redArg(v___x_2801_);
v___x_2803_ = l_StateRefT_x27_instMonad___redArg(v___x_2802_);
v___x_2804_ = l_ReaderT_instMonad___redArg(v___x_2803_);
v___x_2805_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10);
v___x_2806_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21);
v_toMonadRef_2807_ = lean_ctor_get(v___x_2806_, 0);
v___x_2808_ = lean_unsigned_to_nat(0u);
v___x_2809_ = lean_array_get_size(v_hyps_2726_);
v___x_2810_ = lean_nat_dec_lt(v___x_2808_, v___x_2809_);
if (v___x_2810_ == 0)
{
lean_dec_ref(v___x_2804_);
goto v___jp_2739_;
}
else
{
lean_object* v___f_2811_; lean_object* v___f_2812_; lean_object* v___x_2813_; size_t v___x_2814_; size_t v___x_2815_; lean_object* v___x_6068__overap_2816_; lean_object* v___x_2817_; 
v___f_2811_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35);
lean_inc_ref(v_toMonadRef_2807_);
lean_inc_ref(v___x_2804_);
v___f_2812_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps___lam__0___boxed), 18, 4);
lean_closure_set(v___f_2812_, 0, v___x_2804_);
lean_closure_set(v___f_2812_, 1, v___x_2805_);
lean_closure_set(v___f_2812_, 2, v_toMonadRef_2807_);
lean_closure_set(v___f_2812_, 3, v___f_2811_);
v___x_2813_ = lean_box(0);
v___x_2814_ = ((size_t)0ULL);
v___x_2815_ = lean_usize_of_nat(v___x_2809_);
lean_inc_ref(v_hyps_2726_);
v___x_6068__overap_2816_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2804_, v___f_2812_, v_hyps_2726_, v___x_2814_, v___x_2815_, v___x_2813_);
lean_inc(v_a_2737_);
lean_inc_ref(v_a_2736_);
lean_inc(v_a_2735_);
lean_inc_ref(v_a_2734_);
lean_inc(v_a_2733_);
lean_inc_ref(v_a_2732_);
lean_inc(v_a_2731_);
lean_inc_ref(v_a_2730_);
lean_inc(v_a_2729_);
lean_inc(v_a_2728_);
lean_inc_ref(v_a_2727_);
v___x_2817_ = lean_apply_12(v___x_6068__overap_2816_, v_a_2727_, v_a_2728_, v_a_2729_, v_a_2730_, v_a_2731_, v_a_2732_, v_a_2733_, v_a_2734_, v_a_2735_, v_a_2736_, v_a_2737_, lean_box(0));
if (lean_obj_tag(v___x_2817_) == 0)
{
lean_dec_ref_known(v___x_2817_, 1);
goto v___jp_2739_;
}
else
{
lean_dec_ref(v_hyps_2726_);
return v___x_2817_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps___boxed(lean_object* v_hyps_2824_, lean_object* v_a_2825_, lean_object* v_a_2826_, lean_object* v_a_2827_, lean_object* v_a_2828_, lean_object* v_a_2829_, lean_object* v_a_2830_, lean_object* v_a_2831_, lean_object* v_a_2832_, lean_object* v_a_2833_, lean_object* v_a_2834_, lean_object* v_a_2835_, lean_object* v_a_2836_){
_start:
{
lean_object* v_res_2837_; 
v_res_2837_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_addHyps(v_hyps_2824_, v_a_2825_, v_a_2826_, v_a_2827_, v_a_2828_, v_a_2829_, v_a_2830_, v_a_2831_, v_a_2832_, v_a_2833_, v_a_2834_, v_a_2835_);
lean_dec(v_a_2835_);
lean_dec_ref(v_a_2834_);
lean_dec(v_a_2833_);
lean_dec_ref(v_a_2832_);
lean_dec(v_a_2831_);
lean_dec_ref(v_a_2830_);
lean_dec(v_a_2829_);
lean_dec_ref(v_a_2828_);
lean_dec(v_a_2827_);
lean_dec(v_a_2826_);
lean_dec_ref(v_a_2825_);
return v_res_2837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___redArg(lean_object* v_a_2838_){
_start:
{
lean_object* v___x_2840_; lean_object* v_hypotheses_2841_; lean_object* v___x_2842_; 
v___x_2840_ = lean_st_ref_get(v_a_2838_);
v_hypotheses_2841_ = lean_ctor_get(v___x_2840_, 3);
lean_inc_ref(v_hypotheses_2841_);
lean_dec(v___x_2840_);
v___x_2842_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2842_, 0, v_hypotheses_2841_);
return v___x_2842_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___redArg___boxed(lean_object* v_a_2843_, lean_object* v_a_2844_){
_start:
{
lean_object* v_res_2845_; 
v_res_2845_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___redArg(v_a_2843_);
lean_dec(v_a_2843_);
return v_res_2845_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps(lean_object* v_a_2846_, lean_object* v_a_2847_, lean_object* v_a_2848_, lean_object* v_a_2849_, lean_object* v_a_2850_, lean_object* v_a_2851_, lean_object* v_a_2852_, lean_object* v_a_2853_, lean_object* v_a_2854_, lean_object* v_a_2855_, lean_object* v_a_2856_){
_start:
{
lean_object* v___x_2858_; lean_object* v_hypotheses_2859_; lean_object* v___x_2860_; 
v___x_2858_ = lean_st_ref_get(v_a_2847_);
v_hypotheses_2859_ = lean_ctor_get(v___x_2858_, 3);
lean_inc_ref(v_hypotheses_2859_);
lean_dec(v___x_2858_);
v___x_2860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2860_, 0, v_hypotheses_2859_);
return v___x_2860_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed(lean_object* v_a_2861_, lean_object* v_a_2862_, lean_object* v_a_2863_, lean_object* v_a_2864_, lean_object* v_a_2865_, lean_object* v_a_2866_, lean_object* v_a_2867_, lean_object* v_a_2868_, lean_object* v_a_2869_, lean_object* v_a_2870_, lean_object* v_a_2871_, lean_object* v_a_2872_){
_start:
{
lean_object* v_res_2873_; 
v_res_2873_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps(v_a_2861_, v_a_2862_, v_a_2863_, v_a_2864_, v_a_2865_, v_a_2866_, v_a_2867_, v_a_2868_, v_a_2869_, v_a_2870_, v_a_2871_);
lean_dec(v_a_2871_);
lean_dec_ref(v_a_2870_);
lean_dec(v_a_2869_);
lean_dec_ref(v_a_2868_);
lean_dec(v_a_2867_);
lean_dec_ref(v_a_2866_);
lean_dec(v_a_2865_);
lean_dec_ref(v_a_2864_);
lean_dec(v_a_2863_);
lean_dec(v_a_2862_);
lean_dec_ref(v_a_2861_);
return v_res_2873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__0(lean_object* v_hyps_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_, lean_object* v___y_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_){
_start:
{
lean_object* v___x_2887_; lean_object* v_caches_2888_; lean_object* v_typeAnalysis_2889_; lean_object* v_target_2890_; uint8_t v_didChange_2891_; lean_object* v_eprBvProblem_2892_; lean_object* v___x_2894_; uint8_t v_isShared_2895_; uint8_t v_isSharedCheck_2902_; 
v___x_2887_ = lean_st_ref_take(v___y_2876_);
v_caches_2888_ = lean_ctor_get(v___x_2887_, 0);
v_typeAnalysis_2889_ = lean_ctor_get(v___x_2887_, 1);
v_target_2890_ = lean_ctor_get(v___x_2887_, 2);
v_didChange_2891_ = lean_ctor_get_uint8(v___x_2887_, sizeof(void*)*5);
v_eprBvProblem_2892_ = lean_ctor_get(v___x_2887_, 4);
v_isSharedCheck_2902_ = !lean_is_exclusive(v___x_2887_);
if (v_isSharedCheck_2902_ == 0)
{
lean_object* v_unused_2903_; 
v_unused_2903_ = lean_ctor_get(v___x_2887_, 3);
lean_dec(v_unused_2903_);
v___x_2894_ = v___x_2887_;
v_isShared_2895_ = v_isSharedCheck_2902_;
goto v_resetjp_2893_;
}
else
{
lean_inc(v_eprBvProblem_2892_);
lean_inc(v_target_2890_);
lean_inc(v_typeAnalysis_2889_);
lean_inc(v_caches_2888_);
lean_dec(v___x_2887_);
v___x_2894_ = lean_box(0);
v_isShared_2895_ = v_isSharedCheck_2902_;
goto v_resetjp_2893_;
}
v_resetjp_2893_:
{
lean_object* v___x_2896_; lean_object* v___x_2898_; 
v___x_2896_ = lean_box(0);
if (v_isShared_2895_ == 0)
{
lean_ctor_set(v___x_2894_, 3, v_hyps_2874_);
v___x_2898_ = v___x_2894_;
goto v_reusejp_2897_;
}
else
{
lean_object* v_reuseFailAlloc_2901_; 
v_reuseFailAlloc_2901_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2901_, 0, v_caches_2888_);
lean_ctor_set(v_reuseFailAlloc_2901_, 1, v_typeAnalysis_2889_);
lean_ctor_set(v_reuseFailAlloc_2901_, 2, v_target_2890_);
lean_ctor_set(v_reuseFailAlloc_2901_, 3, v_hyps_2874_);
lean_ctor_set(v_reuseFailAlloc_2901_, 4, v_eprBvProblem_2892_);
lean_ctor_set_uint8(v_reuseFailAlloc_2901_, sizeof(void*)*5, v_didChange_2891_);
v___x_2898_ = v_reuseFailAlloc_2901_;
goto v_reusejp_2897_;
}
v_reusejp_2897_:
{
lean_object* v___x_2899_; lean_object* v___x_2900_; 
v___x_2899_ = lean_st_ref_put(v___y_2876_, v___x_2898_);
v___x_2900_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2900_, 0, v___x_2896_);
return v___x_2900_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__0___boxed(lean_object* v_hyps_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_, lean_object* v___y_2915_, lean_object* v___y_2916_){
_start:
{
lean_object* v_res_2917_; 
v_res_2917_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__0(v_hyps_2904_, v___y_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_, v___y_2915_);
lean_dec(v___y_2915_);
lean_dec_ref(v___y_2914_);
lean_dec(v___y_2913_);
lean_dec_ref(v___y_2912_);
lean_dec(v___y_2911_);
lean_dec_ref(v___y_2910_);
lean_dec(v___y_2909_);
lean_dec_ref(v___y_2908_);
lean_dec(v___y_2907_);
lean_dec(v___y_2906_);
lean_dec_ref(v___y_2905_);
return v_res_2917_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__1(lean_object* v_inst_2918_, lean_object* v_hyps_2919_){
_start:
{
lean_object* v___f_2920_; lean_object* v___x_2921_; 
v___f_2920_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__0___boxed), 13, 1);
lean_closure_set(v___f_2920_, 0, v_hyps_2919_);
v___x_2921_ = lean_apply_2(v_inst_2918_, lean_box(0), v___f_2920_);
return v___x_2921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__2(lean_object* v___y_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_){
_start:
{
lean_object* v___x_2934_; lean_object* v_caches_2935_; lean_object* v_typeAnalysis_2936_; lean_object* v_target_2937_; uint8_t v_didChange_2938_; lean_object* v_eprBvProblem_2939_; lean_object* v___x_2941_; uint8_t v_isShared_2942_; uint8_t v_isSharedCheck_2950_; 
v___x_2934_ = lean_st_ref_take(v___y_2923_);
v_caches_2935_ = lean_ctor_get(v___x_2934_, 0);
v_typeAnalysis_2936_ = lean_ctor_get(v___x_2934_, 1);
v_target_2937_ = lean_ctor_get(v___x_2934_, 2);
v_didChange_2938_ = lean_ctor_get_uint8(v___x_2934_, sizeof(void*)*5);
v_eprBvProblem_2939_ = lean_ctor_get(v___x_2934_, 4);
v_isSharedCheck_2950_ = !lean_is_exclusive(v___x_2934_);
if (v_isSharedCheck_2950_ == 0)
{
lean_object* v_unused_2951_; 
v_unused_2951_ = lean_ctor_get(v___x_2934_, 3);
lean_dec(v_unused_2951_);
v___x_2941_ = v___x_2934_;
v_isShared_2942_ = v_isSharedCheck_2950_;
goto v_resetjp_2940_;
}
else
{
lean_inc(v_eprBvProblem_2939_);
lean_inc(v_target_2937_);
lean_inc(v_typeAnalysis_2936_);
lean_inc(v_caches_2935_);
lean_dec(v___x_2934_);
v___x_2941_ = lean_box(0);
v_isShared_2942_ = v_isSharedCheck_2950_;
goto v_resetjp_2940_;
}
v_resetjp_2940_:
{
lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2946_; 
v___x_2943_ = lean_box(0);
v___x_2944_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_run___redArg___closed__3));
if (v_isShared_2942_ == 0)
{
lean_ctor_set(v___x_2941_, 3, v___x_2944_);
v___x_2946_ = v___x_2941_;
goto v_reusejp_2945_;
}
else
{
lean_object* v_reuseFailAlloc_2949_; 
v_reuseFailAlloc_2949_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2949_, 0, v_caches_2935_);
lean_ctor_set(v_reuseFailAlloc_2949_, 1, v_typeAnalysis_2936_);
lean_ctor_set(v_reuseFailAlloc_2949_, 2, v_target_2937_);
lean_ctor_set(v_reuseFailAlloc_2949_, 3, v___x_2944_);
lean_ctor_set(v_reuseFailAlloc_2949_, 4, v_eprBvProblem_2939_);
lean_ctor_set_uint8(v_reuseFailAlloc_2949_, sizeof(void*)*5, v_didChange_2938_);
v___x_2946_ = v_reuseFailAlloc_2949_;
goto v_reusejp_2945_;
}
v_reusejp_2945_:
{
lean_object* v___x_2947_; lean_object* v___x_2948_; 
v___x_2947_ = lean_st_ref_put(v___y_2923_, v___x_2946_);
v___x_2948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2948_, 0, v___x_2943_);
return v___x_2948_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__2___boxed(lean_object* v___y_2952_, lean_object* v___y_2953_, lean_object* v___y_2954_, lean_object* v___y_2955_, lean_object* v___y_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_, lean_object* v___y_2961_, lean_object* v___y_2962_, lean_object* v___y_2963_){
_start:
{
lean_object* v_res_2964_; 
v_res_2964_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__2(v___y_2952_, v___y_2953_, v___y_2954_, v___y_2955_, v___y_2956_, v___y_2957_, v___y_2958_, v___y_2959_, v___y_2960_, v___y_2961_, v___y_2962_);
lean_dec(v___y_2962_);
lean_dec_ref(v___y_2961_);
lean_dec(v___y_2960_);
lean_dec_ref(v___y_2959_);
lean_dec(v___y_2958_);
lean_dec_ref(v___y_2957_);
lean_dec(v___y_2956_);
lean_dec_ref(v___y_2955_);
lean_dec(v___y_2954_);
lean_dec(v___y_2953_);
lean_dec_ref(v___y_2952_);
return v_res_2964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__3(lean_object* v_toPure_2965_, lean_object* v_cls_2966_, lean_object* v_____do__lift_2967_, lean_object* v_____do__lift_2968_){
_start:
{
uint8_t v_hasTrace_2969_; 
v_hasTrace_2969_ = lean_ctor_get_uint8(v_____do__lift_2968_, sizeof(void*)*1);
if (v_hasTrace_2969_ == 0)
{
lean_object* v___x_2970_; lean_object* v___x_2971_; 
lean_dec(v_cls_2966_);
v___x_2970_ = lean_box(v_hasTrace_2969_);
v___x_2971_ = lean_apply_2(v_toPure_2965_, lean_box(0), v___x_2970_);
return v___x_2971_;
}
else
{
lean_object* v___x_2972_; lean_object* v___x_2973_; uint8_t v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; 
v___x_2972_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__27));
v___x_2973_ = l_Lean_Name_append(v___x_2972_, v_cls_2966_);
v___x_2974_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_____do__lift_2967_, v_____do__lift_2968_, v___x_2973_);
lean_dec(v___x_2973_);
v___x_2975_ = lean_box(v___x_2974_);
v___x_2976_ = lean_apply_2(v_toPure_2965_, lean_box(0), v___x_2975_);
return v___x_2976_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__3___boxed(lean_object* v_toPure_2977_, lean_object* v_cls_2978_, lean_object* v_____do__lift_2979_, lean_object* v_____do__lift_2980_){
_start:
{
lean_object* v_res_2981_; 
v_res_2981_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__3(v_toPure_2977_, v_cls_2978_, v_____do__lift_2979_, v_____do__lift_2980_);
lean_dec_ref(v_____do__lift_2980_);
lean_dec_ref(v_____do__lift_2979_);
return v_res_2981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__4(lean_object* v_inst_2982_, lean_object* v_toPure_2983_, lean_object* v_cls_2984_, lean_object* v_toBind_2985_, lean_object* v_____do__lift_2986_){
_start:
{
lean_object* v_getOptionsUnrestricted_2987_; lean_object* v___f_2988_; lean_object* v___x_2989_; 
v_getOptionsUnrestricted_2987_ = lean_ctor_get(v_inst_2982_, 1);
lean_inc(v_getOptionsUnrestricted_2987_);
lean_dec_ref(v_inst_2982_);
v___f_2988_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_2988_, 0, v_toPure_2983_);
lean_closure_set(v___f_2988_, 1, v_cls_2984_);
lean_closure_set(v___f_2988_, 2, v_____do__lift_2986_);
v___x_2989_ = lean_apply_4(v_toBind_2985_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_2987_, v___f_2988_);
return v___x_2989_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1(void){
_start:
{
lean_object* v___x_2991_; lean_object* v___x_2992_; 
v___x_2991_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__0));
v___x_2992_ = l_Lean_stringToMessageData(v___x_2991_);
return v___x_2992_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5(lean_object* v_toPure_2993_, lean_object* v_a_2994_, lean_object* v___y_2995_, lean_object* v_inst_2996_, lean_object* v_inst_2997_, lean_object* v_inst_2998_, lean_object* v_inst_2999_, lean_object* v_cls_3000_, uint8_t v_____do__lift_3001_){
_start:
{
if (v_____do__lift_3001_ == 0)
{
lean_object* v___x_3002_; lean_object* v___x_3003_; 
lean_dec(v_cls_3000_);
lean_dec(v_inst_2999_);
lean_dec_ref(v_inst_2998_);
lean_dec_ref(v_inst_2997_);
lean_dec_ref(v_inst_2996_);
lean_dec_ref(v___y_2995_);
lean_dec_ref(v_a_2994_);
v___x_3002_ = lean_box(0);
v___x_3003_ = lean_apply_2(v_toPure_2993_, lean_box(0), v___x_3002_);
return v___x_3003_;
}
else
{
lean_object* v_type_3004_; lean_object* v_type_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; 
lean_dec(v_toPure_2993_);
v_type_3004_ = lean_ctor_get(v_a_2994_, 1);
lean_inc_ref(v_type_3004_);
lean_dec_ref(v_a_2994_);
v_type_3005_ = lean_ctor_get(v___y_2995_, 1);
lean_inc_ref(v_type_3005_);
lean_dec_ref(v___y_2995_);
v___x_3006_ = l_Lean_MessageData_ofExpr(v_type_3004_);
v___x_3007_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1);
v___x_3008_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3008_, 0, v___x_3006_);
lean_ctor_set(v___x_3008_, 1, v___x_3007_);
v___x_3009_ = l_Lean_MessageData_ofExpr(v_type_3005_);
v___x_3010_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3010_, 0, v___x_3008_);
lean_ctor_set(v___x_3010_, 1, v___x_3009_);
v___x_3011_ = l_Lean_addTrace___redArg(v_inst_2996_, v_inst_2997_, v_inst_2998_, v_inst_2999_, v_cls_3000_, v___x_3010_);
return v___x_3011_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___boxed(lean_object* v_toPure_3012_, lean_object* v_a_3013_, lean_object* v___y_3014_, lean_object* v_inst_3015_, lean_object* v_inst_3016_, lean_object* v_inst_3017_, lean_object* v_inst_3018_, lean_object* v_cls_3019_, lean_object* v_____do__lift_3020_){
_start:
{
uint8_t v_____do__lift_3004__boxed_3021_; lean_object* v_res_3022_; 
v_____do__lift_3004__boxed_3021_ = lean_unbox(v_____do__lift_3020_);
v_res_3022_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5(v_toPure_3012_, v_a_3013_, v___y_3014_, v_inst_3015_, v_inst_3016_, v_inst_3017_, v_inst_3018_, v_cls_3019_, v_____do__lift_3004__boxed_3021_);
return v_res_3022_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__6(lean_object* v_inst_3023_, lean_object* v_inst_3024_, lean_object* v_toPure_3025_, lean_object* v_toBind_3026_, lean_object* v_a_3027_, lean_object* v_inst_3028_, lean_object* v_inst_3029_, lean_object* v_inst_3030_, lean_object* v_x_3031_, lean_object* v___y_3032_){
_start:
{
lean_object* v_getInheritedTraceOptions_3033_; lean_object* v_cls_3034_; lean_object* v___f_3035_; lean_object* v___f_3036_; lean_object* v___x_3037_; lean_object* v___x_3038_; 
v_getInheritedTraceOptions_3033_ = lean_ctor_get(v_inst_3023_, 2);
lean_inc(v_getInheritedTraceOptions_3033_);
v_cls_3034_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
lean_inc_n(v_toBind_3026_, 2);
lean_inc(v_toPure_3025_);
v___f_3035_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__4), 5, 4);
lean_closure_set(v___f_3035_, 0, v_inst_3024_);
lean_closure_set(v___f_3035_, 1, v_toPure_3025_);
lean_closure_set(v___f_3035_, 2, v_cls_3034_);
lean_closure_set(v___f_3035_, 3, v_toBind_3026_);
v___f_3036_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___boxed), 9, 8);
lean_closure_set(v___f_3036_, 0, v_toPure_3025_);
lean_closure_set(v___f_3036_, 1, v_a_3027_);
lean_closure_set(v___f_3036_, 2, v___y_3032_);
lean_closure_set(v___f_3036_, 3, v_inst_3028_);
lean_closure_set(v___f_3036_, 4, v_inst_3023_);
lean_closure_set(v___f_3036_, 5, v_inst_3029_);
lean_closure_set(v___f_3036_, 6, v_inst_3030_);
lean_closure_set(v___f_3036_, 7, v_cls_3034_);
v___x_3037_ = lean_apply_4(v_toBind_3026_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_3033_, v___f_3035_);
v___x_3038_ = lean_apply_4(v_toBind_3026_, lean_box(0), lean_box(0), v___x_3037_, v___f_3036_);
return v___x_3038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__11(lean_object* v_toPure_3039_, lean_object* v_res_3040_, lean_object* v_____r_3041_){
_start:
{
lean_object* v___x_3042_; 
v___x_3042_ = lean_apply_2(v_toPure_3039_, lean_box(0), v_res_3040_);
return v___x_3042_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__7(lean_object* v_inst_3043_, lean_object* v_toBind_3044_, lean_object* v___f_3045_, lean_object* v_____r_3046_){
_start:
{
lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; 
v___x_3047_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_setDidChange___boxed), 12, 0);
v___x_3048_ = lean_apply_2(v_inst_3043_, lean_box(0), v___x_3047_);
v___x_3049_ = lean_apply_4(v_toBind_3044_, lean_box(0), lean_box(0), v___x_3048_, v___f_3045_);
return v___x_3049_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__10(lean_object* v___f_3050_, lean_object* v_____r_3051_){
_start:
{
lean_object* v___x_3052_; 
v___x_3052_ = lean_apply_1(v___f_3050_, v_____r_3051_);
return v___x_3052_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__12(lean_object* v___f_3053_, lean_object* v_type_3054_, lean_object* v_type_3055_, lean_object* v_inst_3056_, lean_object* v_inst_3057_, lean_object* v_inst_3058_, lean_object* v_inst_3059_, lean_object* v_cls_3060_, lean_object* v_toBind_3061_, lean_object* v___f_3062_, uint8_t v_____do__lift_3063_){
_start:
{
if (v_____do__lift_3063_ == 0)
{
lean_object* v___x_3064_; lean_object* v___x_3065_; 
lean_dec(v___f_3062_);
lean_dec(v_toBind_3061_);
lean_dec(v_cls_3060_);
lean_dec(v_inst_3059_);
lean_dec_ref(v_inst_3058_);
lean_dec_ref(v_inst_3057_);
lean_dec_ref(v_inst_3056_);
lean_dec_ref(v_type_3055_);
lean_dec_ref(v_type_3054_);
v___x_3064_ = lean_box(0);
v___x_3065_ = lean_apply_1(v___f_3053_, v___x_3064_);
return v___x_3065_;
}
else
{
lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; 
lean_dec(v___f_3053_);
v___x_3066_ = l_Lean_MessageData_ofExpr(v_type_3054_);
v___x_3067_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1);
v___x_3068_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3068_, 0, v___x_3066_);
lean_ctor_set(v___x_3068_, 1, v___x_3067_);
v___x_3069_ = l_Lean_MessageData_ofExpr(v_type_3055_);
v___x_3070_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3070_, 0, v___x_3068_);
lean_ctor_set(v___x_3070_, 1, v___x_3069_);
v___x_3071_ = l_Lean_addTrace___redArg(v_inst_3056_, v_inst_3057_, v_inst_3058_, v_inst_3059_, v_cls_3060_, v___x_3070_);
v___x_3072_ = lean_apply_4(v_toBind_3061_, lean_box(0), lean_box(0), v___x_3071_, v___f_3062_);
return v___x_3072_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__12___boxed(lean_object* v___f_3073_, lean_object* v_type_3074_, lean_object* v_type_3075_, lean_object* v_inst_3076_, lean_object* v_inst_3077_, lean_object* v_inst_3078_, lean_object* v_inst_3079_, lean_object* v_cls_3080_, lean_object* v_toBind_3081_, lean_object* v___f_3082_, lean_object* v_____do__lift_3083_){
_start:
{
uint8_t v_____do__lift_3104__boxed_3084_; lean_object* v_res_3085_; 
v_____do__lift_3104__boxed_3084_ = lean_unbox(v_____do__lift_3083_);
v_res_3085_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__12(v___f_3073_, v_type_3074_, v_type_3075_, v_inst_3076_, v_inst_3077_, v_inst_3078_, v_inst_3079_, v_cls_3080_, v_toBind_3081_, v___f_3082_, v_____do__lift_3104__boxed_3084_);
return v_res_3085_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__13(lean_object* v_toPure_3086_, lean_object* v_inst_3087_, lean_object* v_toBind_3088_, lean_object* v_inst_3089_, lean_object* v___f_3090_, lean_object* v_a_3091_, lean_object* v_inst_3092_, lean_object* v_inst_3093_, lean_object* v_inst_3094_, lean_object* v_inst_3095_, lean_object* v___f_3096_, lean_object* v_res_3097_){
_start:
{
lean_object* v___x_3098_; lean_object* v_zero_3099_; uint8_t v_isZero_3100_; 
v___x_3098_ = lean_array_get_size(v_res_3097_);
v_zero_3099_ = lean_unsigned_to_nat(0u);
v_isZero_3100_ = lean_nat_dec_eq(v___x_3098_, v_zero_3099_);
if (v_isZero_3100_ == 1)
{
lean_object* v___f_3101_; lean_object* v___f_3102_; lean_object* v___x_3103_; uint8_t v___x_3104_; 
lean_dec(v___f_3096_);
lean_dec(v_inst_3095_);
lean_dec_ref(v_inst_3094_);
lean_dec_ref(v_inst_3093_);
lean_dec_ref(v_inst_3092_);
lean_dec_ref(v_a_3091_);
lean_inc_ref(v_res_3097_);
lean_inc(v_toPure_3086_);
v___f_3101_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__11), 3, 2);
lean_closure_set(v___f_3101_, 0, v_toPure_3086_);
lean_closure_set(v___f_3101_, 1, v_res_3097_);
lean_inc(v_toBind_3088_);
v___f_3102_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__7), 4, 3);
lean_closure_set(v___f_3102_, 0, v_inst_3087_);
lean_closure_set(v___f_3102_, 1, v_toBind_3088_);
lean_closure_set(v___f_3102_, 2, v___f_3101_);
v___x_3103_ = lean_box(0);
v___x_3104_ = lean_nat_dec_lt(v_zero_3099_, v___x_3098_);
if (v___x_3104_ == 0)
{
lean_object* v___x_3105_; lean_object* v___x_3106_; 
lean_dec_ref(v_res_3097_);
lean_dec(v___f_3090_);
lean_dec_ref(v_inst_3089_);
v___x_3105_ = lean_apply_2(v_toPure_3086_, lean_box(0), v___x_3103_);
v___x_3106_ = lean_apply_4(v_toBind_3088_, lean_box(0), lean_box(0), v___x_3105_, v___f_3102_);
return v___x_3106_;
}
else
{
size_t v___x_3107_; size_t v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; 
lean_dec(v_toPure_3086_);
v___x_3107_ = ((size_t)0ULL);
v___x_3108_ = lean_usize_of_nat(v___x_3098_);
v___x_3109_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3089_, v___f_3090_, v_res_3097_, v___x_3107_, v___x_3108_, v___x_3103_);
v___x_3110_ = lean_apply_4(v_toBind_3088_, lean_box(0), lean_box(0), v___x_3109_, v___f_3102_);
return v___x_3110_;
}
}
else
{
lean_object* v_one_3111_; lean_object* v_n_3112_; uint8_t v_isZero_3113_; 
lean_dec(v___f_3090_);
v_one_3111_ = lean_unsigned_to_nat(1u);
v_n_3112_ = lean_nat_sub(v___x_3098_, v_one_3111_);
v_isZero_3113_ = lean_nat_dec_eq(v_n_3112_, v_zero_3099_);
lean_dec(v_n_3112_);
if (v_isZero_3113_ == 1)
{
lean_object* v_newHyp_3114_; lean_object* v_type_3115_; lean_object* v_type_3116_; uint8_t v___x_3117_; 
lean_dec(v___f_3096_);
v_newHyp_3114_ = lean_array_fget_borrowed(v_res_3097_, v_zero_3099_);
v_type_3115_ = lean_ctor_get(v_newHyp_3114_, 1);
v_type_3116_ = lean_ctor_get(v_a_3091_, 1);
lean_inc_ref(v_type_3116_);
lean_dec_ref(v_a_3091_);
v___x_3117_ = lean_expr_eqv(v_type_3115_, v_type_3116_);
if (v___x_3117_ == 0)
{
lean_object* v_getInheritedTraceOptions_3118_; lean_object* v___f_3119_; lean_object* v___f_3120_; lean_object* v___f_3121_; lean_object* v_cls_3122_; lean_object* v___f_3123_; lean_object* v___f_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; 
lean_inc_ref(v_type_3115_);
v_getInheritedTraceOptions_3118_ = lean_ctor_get(v_inst_3092_, 2);
lean_inc(v_getInheritedTraceOptions_3118_);
lean_inc(v_toPure_3086_);
v___f_3119_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__11), 3, 2);
lean_closure_set(v___f_3119_, 0, v_toPure_3086_);
lean_closure_set(v___f_3119_, 1, v_res_3097_);
lean_inc_n(v_toBind_3088_, 4);
v___f_3120_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__7), 4, 3);
lean_closure_set(v___f_3120_, 0, v_inst_3087_);
lean_closure_set(v___f_3120_, 1, v_toBind_3088_);
lean_closure_set(v___f_3120_, 2, v___f_3119_);
lean_inc_ref(v___f_3120_);
v___f_3121_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__10), 2, 1);
lean_closure_set(v___f_3121_, 0, v___f_3120_);
v_cls_3122_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___f_3123_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__4), 5, 4);
lean_closure_set(v___f_3123_, 0, v_inst_3093_);
lean_closure_set(v___f_3123_, 1, v_toPure_3086_);
lean_closure_set(v___f_3123_, 2, v_cls_3122_);
lean_closure_set(v___f_3123_, 3, v_toBind_3088_);
v___f_3124_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__12___boxed), 11, 10);
lean_closure_set(v___f_3124_, 0, v___f_3120_);
lean_closure_set(v___f_3124_, 1, v_type_3116_);
lean_closure_set(v___f_3124_, 2, v_type_3115_);
lean_closure_set(v___f_3124_, 3, v_inst_3089_);
lean_closure_set(v___f_3124_, 4, v_inst_3092_);
lean_closure_set(v___f_3124_, 5, v_inst_3094_);
lean_closure_set(v___f_3124_, 6, v_inst_3095_);
lean_closure_set(v___f_3124_, 7, v_cls_3122_);
lean_closure_set(v___f_3124_, 8, v_toBind_3088_);
lean_closure_set(v___f_3124_, 9, v___f_3121_);
v___x_3125_ = lean_apply_4(v_toBind_3088_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_3118_, v___f_3123_);
v___x_3126_ = lean_apply_4(v_toBind_3088_, lean_box(0), lean_box(0), v___x_3125_, v___f_3124_);
return v___x_3126_;
}
else
{
lean_object* v___x_3127_; 
lean_dec_ref(v_type_3116_);
lean_dec(v_inst_3095_);
lean_dec_ref(v_inst_3094_);
lean_dec_ref(v_inst_3093_);
lean_dec_ref(v_inst_3092_);
lean_dec_ref(v_inst_3089_);
lean_dec(v_toBind_3088_);
lean_dec(v_inst_3087_);
v___x_3127_ = lean_apply_2(v_toPure_3086_, lean_box(0), v_res_3097_);
return v___x_3127_;
}
}
else
{
lean_object* v___f_3128_; lean_object* v___f_3129_; lean_object* v___x_3130_; uint8_t v___x_3131_; 
lean_dec(v_inst_3095_);
lean_dec_ref(v_inst_3094_);
lean_dec_ref(v_inst_3093_);
lean_dec_ref(v_inst_3092_);
lean_dec_ref(v_a_3091_);
lean_inc_ref(v_res_3097_);
lean_inc(v_toPure_3086_);
v___f_3128_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__11), 3, 2);
lean_closure_set(v___f_3128_, 0, v_toPure_3086_);
lean_closure_set(v___f_3128_, 1, v_res_3097_);
lean_inc(v_toBind_3088_);
v___f_3129_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__7), 4, 3);
lean_closure_set(v___f_3129_, 0, v_inst_3087_);
lean_closure_set(v___f_3129_, 1, v_toBind_3088_);
lean_closure_set(v___f_3129_, 2, v___f_3128_);
v___x_3130_ = lean_box(0);
v___x_3131_ = lean_nat_dec_lt(v_zero_3099_, v___x_3098_);
if (v___x_3131_ == 0)
{
lean_object* v___x_3132_; lean_object* v___x_3133_; 
lean_dec_ref(v_res_3097_);
lean_dec(v___f_3096_);
lean_dec_ref(v_inst_3089_);
v___x_3132_ = lean_apply_2(v_toPure_3086_, lean_box(0), v___x_3130_);
v___x_3133_ = lean_apply_4(v_toBind_3088_, lean_box(0), lean_box(0), v___x_3132_, v___f_3129_);
return v___x_3133_;
}
else
{
size_t v___x_3134_; size_t v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; 
lean_dec(v_toPure_3086_);
v___x_3134_ = ((size_t)0ULL);
v___x_3135_ = lean_usize_of_nat(v___x_3098_);
v___x_3136_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3089_, v___f_3096_, v_res_3097_, v___x_3134_, v___x_3135_, v___x_3130_);
v___x_3137_ = lean_apply_4(v_toBind_3088_, lean_box(0), lean_box(0), v___x_3136_, v___f_3129_);
return v___x_3137_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__8(lean_object* v_bs_3138_, lean_object* v_toPure_3139_, lean_object* v_____do__lift_3140_){
_start:
{
lean_object* v___x_3141_; lean_object* v___x_3142_; 
v___x_3141_ = l_Array_append___redArg(v_bs_3138_, v_____do__lift_3140_);
v___x_3142_ = lean_apply_2(v_toPure_3139_, lean_box(0), v___x_3141_);
return v___x_3142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__8___boxed(lean_object* v_bs_3143_, lean_object* v_toPure_3144_, lean_object* v_____do__lift_3145_){
_start:
{
lean_object* v_res_3146_; 
v_res_3146_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__8(v_bs_3143_, v_toPure_3144_, v_____do__lift_3145_);
lean_dec_ref(v_____do__lift_3145_);
return v_res_3146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__9(lean_object* v_inst_3147_, lean_object* v_inst_3148_, lean_object* v_toPure_3149_, lean_object* v_toBind_3150_, lean_object* v_inst_3151_, lean_object* v_inst_3152_, lean_object* v_inst_3153_, lean_object* v_inst_3154_, lean_object* v_f_3155_, lean_object* v_bs_3156_, lean_object* v_a_3157_){
_start:
{
lean_object* v___f_3158_; lean_object* v___f_3159_; lean_object* v___f_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; 
lean_inc(v_inst_3153_);
lean_inc_ref(v_inst_3152_);
lean_inc_ref(v_inst_3151_);
lean_inc_ref_n(v_a_3157_, 2);
lean_inc_n(v_toBind_3150_, 3);
lean_inc_n(v_toPure_3149_, 2);
lean_inc_ref(v_inst_3148_);
lean_inc_ref(v_inst_3147_);
v___f_3158_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__6), 10, 8);
lean_closure_set(v___f_3158_, 0, v_inst_3147_);
lean_closure_set(v___f_3158_, 1, v_inst_3148_);
lean_closure_set(v___f_3158_, 2, v_toPure_3149_);
lean_closure_set(v___f_3158_, 3, v_toBind_3150_);
lean_closure_set(v___f_3158_, 4, v_a_3157_);
lean_closure_set(v___f_3158_, 5, v_inst_3151_);
lean_closure_set(v___f_3158_, 6, v_inst_3152_);
lean_closure_set(v___f_3158_, 7, v_inst_3153_);
lean_inc_ref(v___f_3158_);
v___f_3159_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__13), 12, 11);
lean_closure_set(v___f_3159_, 0, v_toPure_3149_);
lean_closure_set(v___f_3159_, 1, v_inst_3154_);
lean_closure_set(v___f_3159_, 2, v_toBind_3150_);
lean_closure_set(v___f_3159_, 3, v_inst_3151_);
lean_closure_set(v___f_3159_, 4, v___f_3158_);
lean_closure_set(v___f_3159_, 5, v_a_3157_);
lean_closure_set(v___f_3159_, 6, v_inst_3147_);
lean_closure_set(v___f_3159_, 7, v_inst_3148_);
lean_closure_set(v___f_3159_, 8, v_inst_3152_);
lean_closure_set(v___f_3159_, 9, v_inst_3153_);
lean_closure_set(v___f_3159_, 10, v___f_3158_);
v___f_3160_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__8___boxed), 3, 2);
lean_closure_set(v___f_3160_, 0, v_bs_3156_);
lean_closure_set(v___f_3160_, 1, v_toPure_3149_);
v___x_3161_ = lean_apply_1(v_f_3155_, v_a_3157_);
v___x_3162_ = lean_apply_4(v_toBind_3150_, lean_box(0), lean_box(0), v___x_3161_, v___f_3159_);
v___x_3163_ = lean_apply_4(v_toBind_3150_, lean_box(0), lean_box(0), v___x_3162_, v___f_3160_);
return v___x_3163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__14(lean_object* v_hyps_3164_, lean_object* v_toPure_3165_, lean_object* v_toBind_3166_, lean_object* v___f_3167_, lean_object* v_inst_3168_, lean_object* v___f_3169_, lean_object* v_____r_3170_){
_start:
{
lean_object* v___x_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; uint8_t v___x_3174_; 
v___x_3171_ = lean_unsigned_to_nat(0u);
v___x_3172_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_instInhabitedTarget_default___closed__0));
v___x_3173_ = lean_array_get_size(v_hyps_3164_);
v___x_3174_ = lean_nat_dec_lt(v___x_3171_, v___x_3173_);
if (v___x_3174_ == 0)
{
lean_object* v___x_3175_; lean_object* v___x_3176_; 
lean_dec(v___f_3169_);
lean_dec_ref(v_inst_3168_);
lean_dec_ref(v_hyps_3164_);
v___x_3175_ = lean_apply_2(v_toPure_3165_, lean_box(0), v___x_3172_);
v___x_3176_ = lean_apply_4(v_toBind_3166_, lean_box(0), lean_box(0), v___x_3175_, v___f_3167_);
return v___x_3176_;
}
else
{
size_t v___x_3177_; size_t v___x_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; 
lean_dec(v_toPure_3165_);
v___x_3177_ = ((size_t)0ULL);
v___x_3178_ = lean_usize_of_nat(v___x_3173_);
v___x_3179_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3168_, v___f_3169_, v_hyps_3164_, v___x_3177_, v___x_3178_, v___x_3172_);
v___x_3180_ = lean_apply_4(v_toBind_3166_, lean_box(0), lean_box(0), v___x_3179_, v___f_3167_);
return v___x_3180_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__15(lean_object* v_toPure_3181_, lean_object* v_toBind_3182_, lean_object* v___f_3183_, lean_object* v_inst_3184_, lean_object* v___f_3185_, lean_object* v_inst_3186_, lean_object* v___f_3187_, lean_object* v_hyps_3188_){
_start:
{
lean_object* v___f_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; 
lean_inc(v_toBind_3182_);
v___f_3189_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__14), 7, 6);
lean_closure_set(v___f_3189_, 0, v_hyps_3188_);
lean_closure_set(v___f_3189_, 1, v_toPure_3181_);
lean_closure_set(v___f_3189_, 2, v_toBind_3182_);
lean_closure_set(v___f_3189_, 3, v___f_3183_);
lean_closure_set(v___f_3189_, 4, v_inst_3184_);
lean_closure_set(v___f_3189_, 5, v___f_3185_);
v___x_3190_ = lean_apply_2(v_inst_3186_, lean_box(0), v___f_3187_);
v___x_3191_ = lean_apply_4(v_toBind_3182_, lean_box(0), lean_box(0), v___x_3190_, v___f_3189_);
return v___x_3191_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg(lean_object* v_inst_3193_, lean_object* v_inst_3194_, lean_object* v_inst_3195_, lean_object* v_inst_3196_, lean_object* v_inst_3197_, lean_object* v_inst_3198_, lean_object* v_f_3199_){
_start:
{
lean_object* v_toApplicative_3200_; lean_object* v_toBind_3201_; lean_object* v_toPure_3202_; lean_object* v___f_3203_; lean_object* v___f_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; lean_object* v___f_3207_; lean_object* v___f_3208_; lean_object* v___x_3209_; 
v_toApplicative_3200_ = lean_ctor_get(v_inst_3193_, 0);
v_toBind_3201_ = lean_ctor_get(v_inst_3193_, 1);
lean_inc_n(v_toBind_3201_, 3);
v_toPure_3202_ = lean_ctor_get(v_toApplicative_3200_, 1);
lean_inc_n(v_toPure_3202_, 2);
lean_inc_n(v_inst_3198_, 3);
v___f_3203_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__1), 2, 1);
lean_closure_set(v___f_3203_, 0, v_inst_3198_);
v___f_3204_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___closed__0));
v___x_3205_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed), 12, 0);
v___x_3206_ = lean_apply_2(v_inst_3198_, lean_box(0), v___x_3205_);
lean_inc_ref(v_inst_3193_);
v___f_3207_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__9), 11, 9);
lean_closure_set(v___f_3207_, 0, v_inst_3194_);
lean_closure_set(v___f_3207_, 1, v_inst_3195_);
lean_closure_set(v___f_3207_, 2, v_toPure_3202_);
lean_closure_set(v___f_3207_, 3, v_toBind_3201_);
lean_closure_set(v___f_3207_, 4, v_inst_3193_);
lean_closure_set(v___f_3207_, 5, v_inst_3197_);
lean_closure_set(v___f_3207_, 6, v_inst_3196_);
lean_closure_set(v___f_3207_, 7, v_inst_3198_);
lean_closure_set(v___f_3207_, 8, v_f_3199_);
v___f_3208_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__15), 8, 7);
lean_closure_set(v___f_3208_, 0, v_toPure_3202_);
lean_closure_set(v___f_3208_, 1, v_toBind_3201_);
lean_closure_set(v___f_3208_, 2, v___f_3203_);
lean_closure_set(v___f_3208_, 3, v_inst_3193_);
lean_closure_set(v___f_3208_, 4, v___f_3207_);
lean_closure_set(v___f_3208_, 5, v_inst_3198_);
lean_closure_set(v___f_3208_, 6, v___f_3204_);
v___x_3209_ = lean_apply_4(v_toBind_3201_, lean_box(0), lean_box(0), v___x_3206_, v___f_3208_);
return v___x_3209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps(lean_object* v_m_3210_, lean_object* v_inst_3211_, lean_object* v_inst_3212_, lean_object* v_inst_3213_, lean_object* v_inst_3214_, lean_object* v_inst_3215_, lean_object* v_inst_3216_, lean_object* v_f_3217_){
_start:
{
lean_object* v_toApplicative_3218_; lean_object* v_toBind_3219_; lean_object* v_toPure_3220_; lean_object* v___f_3221_; lean_object* v___f_3222_; lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___f_3225_; lean_object* v___f_3226_; lean_object* v___x_3227_; 
v_toApplicative_3218_ = lean_ctor_get(v_inst_3211_, 0);
v_toBind_3219_ = lean_ctor_get(v_inst_3211_, 1);
lean_inc_n(v_toBind_3219_, 3);
v_toPure_3220_ = lean_ctor_get(v_toApplicative_3218_, 1);
lean_inc_n(v_toPure_3220_, 2);
lean_inc_n(v_inst_3216_, 3);
v___f_3221_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__1), 2, 1);
lean_closure_set(v___f_3221_, 0, v_inst_3216_);
v___f_3222_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___closed__0));
v___x_3223_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed), 12, 0);
v___x_3224_ = lean_apply_2(v_inst_3216_, lean_box(0), v___x_3223_);
lean_inc_ref(v_inst_3211_);
v___f_3225_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__9), 11, 9);
lean_closure_set(v___f_3225_, 0, v_inst_3212_);
lean_closure_set(v___f_3225_, 1, v_inst_3213_);
lean_closure_set(v___f_3225_, 2, v_toPure_3220_);
lean_closure_set(v___f_3225_, 3, v_toBind_3219_);
lean_closure_set(v___f_3225_, 4, v_inst_3211_);
lean_closure_set(v___f_3225_, 5, v_inst_3215_);
lean_closure_set(v___f_3225_, 6, v_inst_3214_);
lean_closure_set(v___f_3225_, 7, v_inst_3216_);
lean_closure_set(v___f_3225_, 8, v_f_3217_);
v___f_3226_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__15), 8, 7);
lean_closure_set(v___f_3226_, 0, v_toPure_3220_);
lean_closure_set(v___f_3226_, 1, v_toBind_3219_);
lean_closure_set(v___f_3226_, 2, v___f_3221_);
lean_closure_set(v___f_3226_, 3, v_inst_3211_);
lean_closure_set(v___f_3226_, 4, v___f_3225_);
lean_closure_set(v___f_3226_, 5, v_inst_3216_);
lean_closure_set(v___f_3226_, 6, v___f_3222_);
v___x_3227_ = lean_apply_4(v_toBind_3219_, lean_box(0), lean_box(0), v___x_3224_, v___f_3226_);
return v___x_3227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__0(lean_object* v_toPure_3228_, lean_object* v_____r_3229_){
_start:
{
uint8_t v___x_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; 
v___x_3230_ = 0;
v___x_3231_ = lean_box(v___x_3230_);
v___x_3232_ = lean_apply_2(v_toPure_3228_, lean_box(0), v___x_3231_);
return v___x_3232_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__1(lean_object* v_snd_3233_, lean_object* v___y_3234_, lean_object* v___y_3235_, lean_object* v___y_3236_, lean_object* v___y_3237_, lean_object* v___y_3238_, lean_object* v___y_3239_, lean_object* v___y_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_){
_start:
{
lean_object* v___x_3246_; lean_object* v_caches_3247_; lean_object* v_typeAnalysis_3248_; lean_object* v_target_3249_; uint8_t v_didChange_3250_; lean_object* v_eprBvProblem_3251_; lean_object* v___x_3253_; uint8_t v_isShared_3254_; uint8_t v_isSharedCheck_3261_; 
v___x_3246_ = lean_st_ref_take(v___y_3235_);
v_caches_3247_ = lean_ctor_get(v___x_3246_, 0);
v_typeAnalysis_3248_ = lean_ctor_get(v___x_3246_, 1);
v_target_3249_ = lean_ctor_get(v___x_3246_, 2);
v_didChange_3250_ = lean_ctor_get_uint8(v___x_3246_, sizeof(void*)*5);
v_eprBvProblem_3251_ = lean_ctor_get(v___x_3246_, 4);
v_isSharedCheck_3261_ = !lean_is_exclusive(v___x_3246_);
if (v_isSharedCheck_3261_ == 0)
{
lean_object* v_unused_3262_; 
v_unused_3262_ = lean_ctor_get(v___x_3246_, 3);
lean_dec(v_unused_3262_);
v___x_3253_ = v___x_3246_;
v_isShared_3254_ = v_isSharedCheck_3261_;
goto v_resetjp_3252_;
}
else
{
lean_inc(v_eprBvProblem_3251_);
lean_inc(v_target_3249_);
lean_inc(v_typeAnalysis_3248_);
lean_inc(v_caches_3247_);
lean_dec(v___x_3246_);
v___x_3253_ = lean_box(0);
v_isShared_3254_ = v_isSharedCheck_3261_;
goto v_resetjp_3252_;
}
v_resetjp_3252_:
{
lean_object* v___x_3255_; lean_object* v___x_3257_; 
v___x_3255_ = lean_box(0);
if (v_isShared_3254_ == 0)
{
lean_ctor_set(v___x_3253_, 3, v_snd_3233_);
v___x_3257_ = v___x_3253_;
goto v_reusejp_3256_;
}
else
{
lean_object* v_reuseFailAlloc_3260_; 
v_reuseFailAlloc_3260_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3260_, 0, v_caches_3247_);
lean_ctor_set(v_reuseFailAlloc_3260_, 1, v_typeAnalysis_3248_);
lean_ctor_set(v_reuseFailAlloc_3260_, 2, v_target_3249_);
lean_ctor_set(v_reuseFailAlloc_3260_, 3, v_snd_3233_);
lean_ctor_set(v_reuseFailAlloc_3260_, 4, v_eprBvProblem_3251_);
lean_ctor_set_uint8(v_reuseFailAlloc_3260_, sizeof(void*)*5, v_didChange_3250_);
v___x_3257_ = v_reuseFailAlloc_3260_;
goto v_reusejp_3256_;
}
v_reusejp_3256_:
{
lean_object* v___x_3258_; lean_object* v___x_3259_; 
v___x_3258_ = lean_st_ref_put(v___y_3235_, v___x_3257_);
v___x_3259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3259_, 0, v___x_3255_);
return v___x_3259_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__1___boxed(lean_object* v_snd_3263_, lean_object* v___y_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_){
_start:
{
lean_object* v_res_3276_; 
v_res_3276_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__1(v_snd_3263_, v___y_3264_, v___y_3265_, v___y_3266_, v___y_3267_, v___y_3268_, v___y_3269_, v___y_3270_, v___y_3271_, v___y_3272_, v___y_3273_, v___y_3274_);
lean_dec(v___y_3274_);
lean_dec_ref(v___y_3273_);
lean_dec(v___y_3272_);
lean_dec_ref(v___y_3271_);
lean_dec(v___y_3270_);
lean_dec_ref(v___y_3269_);
lean_dec(v___y_3268_);
lean_dec_ref(v___y_3267_);
lean_dec(v___y_3266_);
lean_dec(v___y_3265_);
lean_dec_ref(v___y_3264_);
return v_res_3276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__2(lean_object* v_inst_3277_, lean_object* v_toBind_3278_, lean_object* v___f_3279_, lean_object* v_toPure_3280_, lean_object* v_____s_3281_){
_start:
{
lean_object* v_fst_3282_; 
v_fst_3282_ = lean_ctor_get(v_____s_3281_, 0);
if (lean_obj_tag(v_fst_3282_) == 0)
{
lean_object* v_snd_3283_; lean_object* v___f_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; 
lean_dec(v_toPure_3280_);
v_snd_3283_ = lean_ctor_get(v_____s_3281_, 1);
lean_inc(v_snd_3283_);
lean_dec_ref(v_____s_3281_);
v___f_3284_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__1___boxed), 13, 1);
lean_closure_set(v___f_3284_, 0, v_snd_3283_);
v___x_3285_ = lean_apply_2(v_inst_3277_, lean_box(0), v___f_3284_);
v___x_3286_ = lean_apply_4(v_toBind_3278_, lean_box(0), lean_box(0), v___x_3285_, v___f_3279_);
return v___x_3286_;
}
else
{
lean_object* v_val_3287_; lean_object* v___x_3288_; 
lean_inc_ref(v_fst_3282_);
lean_dec_ref(v_____s_3281_);
lean_dec(v___f_3279_);
lean_dec(v_toBind_3278_);
lean_dec(v_inst_3277_);
v_val_3287_ = lean_ctor_get(v_fst_3282_, 0);
lean_inc(v_val_3287_);
lean_dec_ref_known(v_fst_3282_, 1);
v___x_3288_ = lean_apply_2(v_toPure_3280_, lean_box(0), v_val_3287_);
return v___x_3288_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__3(lean_object* v_toPure_3289_, lean_object* v_____do__lift_3290_){
_start:
{
lean_object* v___x_3291_; 
v___x_3291_ = lean_apply_2(v_toPure_3289_, lean_box(0), v_____do__lift_3290_);
return v___x_3291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__4(lean_object* v_toPure_3292_, lean_object* v_next_3293_, lean_object* v_G_3294_, lean_object* v_____do__lift_3295_){
_start:
{
if (lean_obj_tag(v_____do__lift_3295_) == 0)
{
lean_object* v_a_3296_; lean_object* v___x_3297_; 
lean_dec(v_G_3294_);
v_a_3296_ = lean_ctor_get(v_____do__lift_3295_, 0);
lean_inc(v_a_3296_);
lean_dec_ref_known(v_____do__lift_3295_, 1);
v___x_3297_ = lean_apply_2(v_toPure_3292_, lean_box(0), v_a_3296_);
return v___x_3297_;
}
else
{
lean_object* v_a_3298_; lean_object* v___x_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; 
lean_dec(v_toPure_3292_);
v_a_3298_ = lean_ctor_get(v_____do__lift_3295_, 0);
lean_inc(v_a_3298_);
lean_dec_ref_known(v_____do__lift_3295_, 1);
v___x_3299_ = lean_unsigned_to_nat(1u);
v___x_3300_ = lean_nat_add(v_next_3293_, v___x_3299_);
v___x_3301_ = lean_apply_4(v_G_3294_, v___x_3300_, v_a_3298_, lean_box(0), lean_box(0));
return v___x_3301_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__4___boxed(lean_object* v_toPure_3302_, lean_object* v_next_3303_, lean_object* v_G_3304_, lean_object* v_____do__lift_3305_){
_start:
{
lean_object* v_res_3306_; 
v_res_3306_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__4(v_toPure_3302_, v_next_3303_, v_G_3304_, v_____do__lift_3305_);
lean_dec(v_next_3303_);
return v_res_3306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__5(uint8_t v___x_3307_, lean_object* v_snd_3308_, lean_object* v_toPure_3309_, lean_object* v_____r_3310_){
_start:
{
lean_object* v___x_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; 
v___x_3311_ = lean_box(v___x_3307_);
v___x_3312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3312_, 0, v___x_3311_);
v___x_3313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3313_, 0, v___x_3312_);
lean_ctor_set(v___x_3313_, 1, v_snd_3308_);
v___x_3314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3314_, 0, v___x_3313_);
v___x_3315_ = lean_apply_2(v_toPure_3309_, lean_box(0), v___x_3314_);
return v___x_3315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__5___boxed(lean_object* v___x_3316_, lean_object* v_snd_3317_, lean_object* v_toPure_3318_, lean_object* v_____r_3319_){
_start:
{
uint8_t v___x_1726__boxed_3320_; lean_object* v_res_3321_; 
v___x_1726__boxed_3320_ = lean_unbox(v___x_3316_);
v_res_3321_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__5(v___x_1726__boxed_3320_, v_snd_3317_, v_toPure_3318_, v_____r_3319_);
return v_res_3321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__6(lean_object* v_snd_3322_, lean_object* v_newHyp_3323_, lean_object* v___x_3324_, lean_object* v_toPure_3325_, lean_object* v_____r_3326_){
_start:
{
lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; 
v___x_3327_ = lean_array_push(v_snd_3322_, v_newHyp_3323_);
v___x_3328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3328_, 0, v___x_3324_);
lean_ctor_set(v___x_3328_, 1, v___x_3327_);
v___x_3329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3329_, 0, v___x_3328_);
v___x_3330_ = lean_apply_2(v_toPure_3325_, lean_box(0), v___x_3329_);
return v___x_3330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__10(lean_object* v_toPure_3331_, lean_object* v___x_3332_, lean_object* v_____do__lift_3333_, lean_object* v_____do__lift_3334_){
_start:
{
uint8_t v_hasTrace_3335_; 
v_hasTrace_3335_ = lean_ctor_get_uint8(v_____do__lift_3334_, sizeof(void*)*1);
if (v_hasTrace_3335_ == 0)
{
lean_object* v___x_3336_; lean_object* v___x_3337_; 
lean_dec(v___x_3332_);
v___x_3336_ = lean_box(v_hasTrace_3335_);
v___x_3337_ = lean_apply_2(v_toPure_3331_, lean_box(0), v___x_3336_);
return v___x_3337_;
}
else
{
lean_object* v___x_3338_; lean_object* v___x_3339_; uint8_t v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; 
v___x_3338_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__27));
v___x_3339_ = l_Lean_Name_append(v___x_3338_, v___x_3332_);
v___x_3340_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_____do__lift_3333_, v_____do__lift_3334_, v___x_3339_);
lean_dec(v___x_3339_);
v___x_3341_ = lean_box(v___x_3340_);
v___x_3342_ = lean_apply_2(v_toPure_3331_, lean_box(0), v___x_3341_);
return v___x_3342_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__10___boxed(lean_object* v_toPure_3343_, lean_object* v___x_3344_, lean_object* v_____do__lift_3345_, lean_object* v_____do__lift_3346_){
_start:
{
lean_object* v_res_3347_; 
v_res_3347_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__10(v_toPure_3343_, v___x_3344_, v_____do__lift_3345_, v_____do__lift_3346_);
lean_dec_ref(v_____do__lift_3346_);
lean_dec_ref(v_____do__lift_3345_);
return v_res_3347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__7(lean_object* v_inst_3348_, lean_object* v_toPure_3349_, lean_object* v___x_3350_, lean_object* v_toBind_3351_, lean_object* v_____do__lift_3352_){
_start:
{
lean_object* v_getOptionsUnrestricted_3353_; lean_object* v___f_3354_; lean_object* v___x_3355_; 
v_getOptionsUnrestricted_3353_ = lean_ctor_get(v_inst_3348_, 1);
lean_inc(v_getOptionsUnrestricted_3353_);
lean_dec_ref(v_inst_3348_);
v___f_3354_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__10___boxed), 4, 3);
lean_closure_set(v___f_3354_, 0, v_toPure_3349_);
lean_closure_set(v___f_3354_, 1, v___x_3350_);
lean_closure_set(v___f_3354_, 2, v_____do__lift_3352_);
v___x_3355_ = lean_apply_4(v_toBind_3351_, lean_box(0), lean_box(0), v_getOptionsUnrestricted_3353_, v___f_3354_);
return v___x_3355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__8(lean_object* v___f_3356_, lean_object* v_type_3357_, lean_object* v_type_3358_, lean_object* v_inst_3359_, lean_object* v_inst_3360_, lean_object* v_toMonadRef_3361_, lean_object* v_inst_3362_, lean_object* v___x_3363_, lean_object* v_toBind_3364_, lean_object* v___f_3365_, uint8_t v_____do__lift_3366_){
_start:
{
if (v_____do__lift_3366_ == 0)
{
lean_object* v___x_3367_; lean_object* v___x_3368_; 
lean_dec(v___f_3365_);
lean_dec(v_toBind_3364_);
lean_dec(v___x_3363_);
lean_dec(v_inst_3362_);
lean_dec_ref(v_toMonadRef_3361_);
lean_dec_ref(v_inst_3360_);
lean_dec_ref(v_inst_3359_);
lean_dec_ref(v_type_3358_);
lean_dec_ref(v_type_3357_);
v___x_3367_ = lean_box(0);
v___x_3368_ = lean_apply_1(v___f_3356_, v___x_3367_);
return v___x_3368_;
}
else
{
lean_object* v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; 
lean_dec(v___f_3356_);
v___x_3369_ = l_Lean_MessageData_ofExpr(v_type_3357_);
v___x_3370_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1);
v___x_3371_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3371_, 0, v___x_3369_);
lean_ctor_set(v___x_3371_, 1, v___x_3370_);
v___x_3372_ = l_Lean_MessageData_ofExpr(v_type_3358_);
v___x_3373_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3373_, 0, v___x_3371_);
lean_ctor_set(v___x_3373_, 1, v___x_3372_);
v___x_3374_ = l_Lean_addTrace___redArg(v_inst_3359_, v_inst_3360_, v_toMonadRef_3361_, v_inst_3362_, v___x_3363_, v___x_3373_);
v___x_3375_ = lean_apply_4(v_toBind_3364_, lean_box(0), lean_box(0), v___x_3374_, v___f_3365_);
return v___x_3375_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__8___boxed(lean_object* v___f_3376_, lean_object* v_type_3377_, lean_object* v_type_3378_, lean_object* v_inst_3379_, lean_object* v_inst_3380_, lean_object* v_toMonadRef_3381_, lean_object* v_inst_3382_, lean_object* v___x_3383_, lean_object* v_toBind_3384_, lean_object* v___f_3385_, lean_object* v_____do__lift_3386_){
_start:
{
uint8_t v_____do__lift_1800__boxed_3387_; lean_object* v_res_3388_; 
v_____do__lift_1800__boxed_3387_ = lean_unbox(v_____do__lift_3386_);
v_res_3388_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__8(v___f_3376_, v_type_3377_, v_type_3378_, v_inst_3379_, v_inst_3380_, v_toMonadRef_3381_, v_inst_3382_, v___x_3383_, v_toBind_3384_, v___f_3385_, v_____do__lift_1800__boxed_3387_);
return v_res_3388_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__9(lean_object* v___x_3389_, lean_object* v_snd_3390_, lean_object* v___x_3391_, lean_object* v_toPure_3392_, lean_object* v_inst_3393_, lean_object* v_inst_3394_, lean_object* v_toBind_3395_, lean_object* v_inst_3396_, lean_object* v_inst_3397_, lean_object* v_toMonadRef_3398_, lean_object* v_inst_3399_, lean_object* v___f_3400_, lean_object* v_newHyp_3401_){
_start:
{
lean_object* v_type_3402_; lean_object* v_value_3403_; uint8_t v___x_3404_; 
v_type_3402_ = lean_ctor_get(v_newHyp_3401_, 1);
v_value_3403_ = lean_ctor_get(v_newHyp_3401_, 2);
v___x_3404_ = l_Lean_Expr_isFalse(v_type_3402_);
if (v___x_3404_ == 0)
{
lean_object* v_type_3405_; lean_object* v___f_3406_; uint8_t v___x_3407_; 
lean_dec(v___f_3400_);
v_type_3405_ = lean_ctor_get(v___x_3389_, 1);
lean_inc_ref(v_type_3405_);
lean_dec_ref(v___x_3389_);
lean_inc(v_toPure_3392_);
lean_inc(v___x_3391_);
lean_inc_ref(v_newHyp_3401_);
lean_inc(v_snd_3390_);
v___f_3406_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__6), 5, 4);
lean_closure_set(v___f_3406_, 0, v_snd_3390_);
lean_closure_set(v___f_3406_, 1, v_newHyp_3401_);
lean_closure_set(v___f_3406_, 2, v___x_3391_);
lean_closure_set(v___f_3406_, 3, v_toPure_3392_);
v___x_3407_ = lean_expr_eqv(v_type_3405_, v_type_3402_);
if (v___x_3407_ == 0)
{
lean_object* v_getInheritedTraceOptions_3408_; lean_object* v___f_3409_; lean_object* v___f_3410_; lean_object* v___f_3411_; lean_object* v___x_3412_; lean_object* v___f_3413_; lean_object* v___f_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; 
lean_inc_ref(v_type_3402_);
lean_dec_ref(v_newHyp_3401_);
lean_dec(v___x_3391_);
lean_dec(v_snd_3390_);
v_getInheritedTraceOptions_3408_ = lean_ctor_get(v_inst_3393_, 2);
lean_inc(v_getInheritedTraceOptions_3408_);
v___f_3409_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__10), 2, 1);
lean_closure_set(v___f_3409_, 0, v___f_3406_);
lean_inc_n(v_toBind_3395_, 4);
v___f_3410_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__7), 4, 3);
lean_closure_set(v___f_3410_, 0, v_inst_3394_);
lean_closure_set(v___f_3410_, 1, v_toBind_3395_);
lean_closure_set(v___f_3410_, 2, v___f_3409_);
lean_inc_ref(v___f_3410_);
v___f_3411_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__10), 2, 1);
lean_closure_set(v___f_3411_, 0, v___f_3410_);
v___x_3412_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___f_3413_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__7), 5, 4);
lean_closure_set(v___f_3413_, 0, v_inst_3396_);
lean_closure_set(v___f_3413_, 1, v_toPure_3392_);
lean_closure_set(v___f_3413_, 2, v___x_3412_);
lean_closure_set(v___f_3413_, 3, v_toBind_3395_);
v___f_3414_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__8___boxed), 11, 10);
lean_closure_set(v___f_3414_, 0, v___f_3410_);
lean_closure_set(v___f_3414_, 1, v_type_3405_);
lean_closure_set(v___f_3414_, 2, v_type_3402_);
lean_closure_set(v___f_3414_, 3, v_inst_3397_);
lean_closure_set(v___f_3414_, 4, v_inst_3393_);
lean_closure_set(v___f_3414_, 5, v_toMonadRef_3398_);
lean_closure_set(v___f_3414_, 6, v_inst_3399_);
lean_closure_set(v___f_3414_, 7, v___x_3412_);
lean_closure_set(v___f_3414_, 8, v_toBind_3395_);
lean_closure_set(v___f_3414_, 9, v___f_3411_);
v___x_3415_ = lean_apply_4(v_toBind_3395_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_3408_, v___f_3413_);
v___x_3416_ = lean_apply_4(v_toBind_3395_, lean_box(0), lean_box(0), v___x_3415_, v___f_3414_);
return v___x_3416_;
}
else
{
lean_object* v___x_3417_; lean_object* v___x_3418_; 
lean_dec_ref(v___f_3406_);
lean_dec_ref(v_type_3405_);
lean_dec(v_inst_3399_);
lean_dec_ref(v_toMonadRef_3398_);
lean_dec_ref(v_inst_3397_);
lean_dec_ref(v_inst_3396_);
lean_dec(v_toBind_3395_);
lean_dec(v_inst_3394_);
lean_dec_ref(v_inst_3393_);
v___x_3417_ = lean_box(0);
v___x_3418_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__6(v_snd_3390_, v_newHyp_3401_, v___x_3391_, v_toPure_3392_, v___x_3417_);
return v___x_3418_;
}
}
else
{
lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; 
lean_inc_ref(v_value_3403_);
lean_dec_ref(v_newHyp_3401_);
lean_dec(v_inst_3399_);
lean_dec_ref(v_toMonadRef_3398_);
lean_dec_ref(v_inst_3397_);
lean_dec_ref(v_inst_3396_);
lean_dec_ref(v_inst_3393_);
lean_dec(v_toPure_3392_);
lean_dec(v___x_3391_);
lean_dec(v_snd_3390_);
lean_dec_ref(v___x_3389_);
v___x_3419_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___boxed), 13, 1);
lean_closure_set(v___x_3419_, 0, v_value_3403_);
v___x_3420_ = lean_apply_2(v_inst_3394_, lean_box(0), v___x_3419_);
v___x_3421_ = lean_apply_4(v_toBind_3395_, lean_box(0), lean_box(0), v___x_3420_, v___f_3400_);
return v___x_3421_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__11(lean_object* v___x_3422_, lean_object* v_toPure_3423_, lean_object* v_hyps_3424_, lean_object* v___x_3425_, lean_object* v_inst_3426_, lean_object* v_inst_3427_, lean_object* v_toBind_3428_, lean_object* v_inst_3429_, lean_object* v_inst_3430_, lean_object* v_toMonadRef_3431_, lean_object* v_inst_3432_, lean_object* v_f_3433_, lean_object* v___f_3434_, lean_object* v_next_3435_, lean_object* v_acc_3436_, lean_object* v_h_3437_, lean_object* v_G_3438_){
_start:
{
uint8_t v___x_3439_; 
v___x_3439_ = lean_nat_dec_lt(v_next_3435_, v___x_3422_);
if (v___x_3439_ == 0)
{
lean_object* v___x_3440_; 
lean_dec(v_G_3438_);
lean_dec(v_next_3435_);
lean_dec(v___f_3434_);
lean_dec(v_f_3433_);
lean_dec(v_inst_3432_);
lean_dec_ref(v_toMonadRef_3431_);
lean_dec_ref(v_inst_3430_);
lean_dec_ref(v_inst_3429_);
lean_dec(v_toBind_3428_);
lean_dec(v_inst_3427_);
lean_dec_ref(v_inst_3426_);
lean_dec(v___x_3425_);
v___x_3440_ = lean_apply_2(v_toPure_3423_, lean_box(0), v_acc_3436_);
return v___x_3440_;
}
else
{
lean_object* v_snd_3441_; lean_object* v___f_3442_; lean_object* v___x_3443_; lean_object* v___f_3444_; lean_object* v___x_3445_; lean_object* v___f_3446_; lean_object* v___x_3447_; lean_object* v___x_3448_; lean_object* v___x_3449_; lean_object* v___x_3450_; 
v_snd_3441_ = lean_ctor_get(v_acc_3436_, 1);
lean_inc_n(v_snd_3441_, 2);
lean_dec_ref(v_acc_3436_);
lean_inc(v_next_3435_);
lean_inc_n(v_toPure_3423_, 2);
v___f_3442_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__4___boxed), 4, 3);
lean_closure_set(v___f_3442_, 0, v_toPure_3423_);
lean_closure_set(v___f_3442_, 1, v_next_3435_);
lean_closure_set(v___f_3442_, 2, v_G_3438_);
v___x_3443_ = lean_box(v___x_3439_);
v___f_3444_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_3444_, 0, v___x_3443_);
lean_closure_set(v___f_3444_, 1, v_snd_3441_);
lean_closure_set(v___f_3444_, 2, v_toPure_3423_);
v___x_3445_ = lean_array_fget_borrowed(v_hyps_3424_, v_next_3435_);
lean_inc_n(v_toBind_3428_, 3);
lean_inc_n(v___x_3445_, 2);
v___f_3446_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__9), 13, 12);
lean_closure_set(v___f_3446_, 0, v___x_3445_);
lean_closure_set(v___f_3446_, 1, v_snd_3441_);
lean_closure_set(v___f_3446_, 2, v___x_3425_);
lean_closure_set(v___f_3446_, 3, v_toPure_3423_);
lean_closure_set(v___f_3446_, 4, v_inst_3426_);
lean_closure_set(v___f_3446_, 5, v_inst_3427_);
lean_closure_set(v___f_3446_, 6, v_toBind_3428_);
lean_closure_set(v___f_3446_, 7, v_inst_3429_);
lean_closure_set(v___f_3446_, 8, v_inst_3430_);
lean_closure_set(v___f_3446_, 9, v_toMonadRef_3431_);
lean_closure_set(v___f_3446_, 10, v_inst_3432_);
lean_closure_set(v___f_3446_, 11, v___f_3444_);
v___x_3447_ = lean_apply_2(v_f_3433_, v_next_3435_, v___x_3445_);
v___x_3448_ = lean_apply_4(v_toBind_3428_, lean_box(0), lean_box(0), v___x_3447_, v___f_3446_);
v___x_3449_ = lean_apply_4(v_toBind_3428_, lean_box(0), lean_box(0), v___x_3448_, v___f_3434_);
v___x_3450_ = lean_apply_4(v_toBind_3428_, lean_box(0), lean_box(0), v___x_3449_, v___f_3442_);
return v___x_3450_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__11___boxed(lean_object** _args){
lean_object* v___x_3451_ = _args[0];
lean_object* v_toPure_3452_ = _args[1];
lean_object* v_hyps_3453_ = _args[2];
lean_object* v___x_3454_ = _args[3];
lean_object* v_inst_3455_ = _args[4];
lean_object* v_inst_3456_ = _args[5];
lean_object* v_toBind_3457_ = _args[6];
lean_object* v_inst_3458_ = _args[7];
lean_object* v_inst_3459_ = _args[8];
lean_object* v_toMonadRef_3460_ = _args[9];
lean_object* v_inst_3461_ = _args[10];
lean_object* v_f_3462_ = _args[11];
lean_object* v___f_3463_ = _args[12];
lean_object* v_next_3464_ = _args[13];
lean_object* v_acc_3465_ = _args[14];
lean_object* v_h_3466_ = _args[15];
lean_object* v_G_3467_ = _args[16];
_start:
{
lean_object* v_res_3468_; 
v_res_3468_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__11(v___x_3451_, v_toPure_3452_, v_hyps_3453_, v___x_3454_, v_inst_3455_, v_inst_3456_, v_toBind_3457_, v_inst_3458_, v_inst_3459_, v_toMonadRef_3460_, v_inst_3461_, v_f_3462_, v___f_3463_, v_next_3464_, v_acc_3465_, v_h_3466_, v_G_3467_);
lean_dec_ref(v_hyps_3453_);
lean_dec(v___x_3451_);
return v_res_3468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__12(lean_object* v_toPure_3469_, lean_object* v_inst_3470_, lean_object* v_inst_3471_, lean_object* v_toBind_3472_, lean_object* v_inst_3473_, lean_object* v_inst_3474_, lean_object* v_toMonadRef_3475_, lean_object* v_inst_3476_, lean_object* v_f_3477_, lean_object* v___f_3478_, lean_object* v___f_3479_, lean_object* v_hyps_3480_){
_start:
{
lean_object* v___x_3481_; lean_object* v_newHyps_3482_; lean_object* v___x_3483_; lean_object* v___x_3484_; lean_object* v___f_3485_; lean_object* v___x_3486_; lean_object* v___x_3487_; lean_object* v___x_3488_; 
v___x_3481_ = lean_array_get_size(v_hyps_3480_);
v_newHyps_3482_ = lean_mk_empty_array_with_capacity(v___x_3481_);
v___x_3483_ = lean_unsigned_to_nat(0u);
v___x_3484_ = lean_box(0);
lean_inc(v_toBind_3472_);
v___f_3485_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__11___boxed), 17, 13);
lean_closure_set(v___f_3485_, 0, v___x_3481_);
lean_closure_set(v___f_3485_, 1, v_toPure_3469_);
lean_closure_set(v___f_3485_, 2, v_hyps_3480_);
lean_closure_set(v___f_3485_, 3, v___x_3484_);
lean_closure_set(v___f_3485_, 4, v_inst_3470_);
lean_closure_set(v___f_3485_, 5, v_inst_3471_);
lean_closure_set(v___f_3485_, 6, v_toBind_3472_);
lean_closure_set(v___f_3485_, 7, v_inst_3473_);
lean_closure_set(v___f_3485_, 8, v_inst_3474_);
lean_closure_set(v___f_3485_, 9, v_toMonadRef_3475_);
lean_closure_set(v___f_3485_, 10, v_inst_3476_);
lean_closure_set(v___f_3485_, 11, v_f_3477_);
lean_closure_set(v___f_3485_, 12, v___f_3478_);
v___x_3486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3486_, 0, v___x_3484_);
lean_ctor_set(v___x_3486_, 1, v_newHyps_3482_);
v___x_3487_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_3485_, v___x_3483_, v___x_3486_, lean_box(0));
v___x_3488_ = lean_apply_4(v_toBind_3472_, lean_box(0), lean_box(0), v___x_3487_, v___f_3479_);
return v___x_3488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg(lean_object* v_inst_3489_, lean_object* v_inst_3490_, lean_object* v_inst_3491_, lean_object* v_inst_3492_, lean_object* v_inst_3493_, lean_object* v_inst_3494_, lean_object* v_f_3495_){
_start:
{
lean_object* v_toApplicative_3496_; lean_object* v_toBind_3497_; lean_object* v_toPure_3498_; lean_object* v_toMonadRef_3499_; lean_object* v___x_3500_; lean_object* v___x_3501_; lean_object* v___f_3502_; lean_object* v___f_3503_; lean_object* v___f_3504_; lean_object* v___f_3505_; lean_object* v___x_3506_; 
v_toApplicative_3496_ = lean_ctor_get(v_inst_3489_, 0);
v_toBind_3497_ = lean_ctor_get(v_inst_3489_, 1);
lean_inc_n(v_toBind_3497_, 3);
v_toPure_3498_ = lean_ctor_get(v_toApplicative_3496_, 1);
lean_inc_n(v_toPure_3498_, 4);
v_toMonadRef_3499_ = lean_ctor_get(v_inst_3491_, 1);
lean_inc_ref(v_toMonadRef_3499_);
lean_dec_ref(v_inst_3491_);
v___x_3500_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed), 12, 0);
lean_inc_n(v_inst_3490_, 2);
v___x_3501_ = lean_apply_2(v_inst_3490_, lean_box(0), v___x_3500_);
v___f_3502_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3502_, 0, v_toPure_3498_);
v___f_3503_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3503_, 0, v_inst_3490_);
lean_closure_set(v___f_3503_, 1, v_toBind_3497_);
lean_closure_set(v___f_3503_, 2, v___f_3502_);
lean_closure_set(v___f_3503_, 3, v_toPure_3498_);
v___f_3504_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__3), 2, 1);
lean_closure_set(v___f_3504_, 0, v_toPure_3498_);
v___f_3505_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__12), 12, 11);
lean_closure_set(v___f_3505_, 0, v_toPure_3498_);
lean_closure_set(v___f_3505_, 1, v_inst_3492_);
lean_closure_set(v___f_3505_, 2, v_inst_3490_);
lean_closure_set(v___f_3505_, 3, v_toBind_3497_);
lean_closure_set(v___f_3505_, 4, v_inst_3493_);
lean_closure_set(v___f_3505_, 5, v_inst_3489_);
lean_closure_set(v___f_3505_, 6, v_toMonadRef_3499_);
lean_closure_set(v___f_3505_, 7, v_inst_3494_);
lean_closure_set(v___f_3505_, 8, v_f_3495_);
lean_closure_set(v___f_3505_, 9, v___f_3504_);
lean_closure_set(v___f_3505_, 10, v___f_3503_);
v___x_3506_ = lean_apply_4(v_toBind_3497_, lean_box(0), lean_box(0), v___x_3501_, v___f_3505_);
return v___x_3506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps(lean_object* v_m_3507_, lean_object* v_inst_3508_, lean_object* v_inst_3509_, lean_object* v_inst_3510_, lean_object* v_inst_3511_, lean_object* v_inst_3512_, lean_object* v_inst_3513_, lean_object* v_inst_3514_, lean_object* v_inst_3515_, lean_object* v_f_3516_){
_start:
{
lean_object* v_toApplicative_3517_; lean_object* v_toBind_3518_; lean_object* v_toPure_3519_; lean_object* v_toMonadRef_3520_; lean_object* v___x_3521_; lean_object* v___x_3522_; lean_object* v___f_3523_; lean_object* v___f_3524_; lean_object* v___f_3525_; lean_object* v___f_3526_; lean_object* v___x_3527_; 
v_toApplicative_3517_ = lean_ctor_get(v_inst_3508_, 0);
v_toBind_3518_ = lean_ctor_get(v_inst_3508_, 1);
lean_inc_n(v_toBind_3518_, 3);
v_toPure_3519_ = lean_ctor_get(v_toApplicative_3517_, 1);
lean_inc_n(v_toPure_3519_, 4);
v_toMonadRef_3520_ = lean_ctor_get(v_inst_3510_, 1);
lean_inc_ref(v_toMonadRef_3520_);
lean_dec_ref(v_inst_3510_);
v___x_3521_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed), 12, 0);
lean_inc_n(v_inst_3509_, 2);
v___x_3522_ = lean_apply_2(v_inst_3509_, lean_box(0), v___x_3521_);
v___f_3523_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3523_, 0, v_toPure_3519_);
v___f_3524_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3524_, 0, v_inst_3509_);
lean_closure_set(v___f_3524_, 1, v_toBind_3518_);
lean_closure_set(v___f_3524_, 2, v___f_3523_);
lean_closure_set(v___f_3524_, 3, v_toPure_3519_);
v___f_3525_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__3), 2, 1);
lean_closure_set(v___f_3525_, 0, v_toPure_3519_);
v___f_3526_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__12), 12, 11);
lean_closure_set(v___f_3526_, 0, v_toPure_3519_);
lean_closure_set(v___f_3526_, 1, v_inst_3512_);
lean_closure_set(v___f_3526_, 2, v_inst_3509_);
lean_closure_set(v___f_3526_, 3, v_toBind_3518_);
lean_closure_set(v___f_3526_, 4, v_inst_3513_);
lean_closure_set(v___f_3526_, 5, v_inst_3508_);
lean_closure_set(v___f_3526_, 6, v_toMonadRef_3520_);
lean_closure_set(v___f_3526_, 7, v_inst_3514_);
lean_closure_set(v___f_3526_, 8, v_f_3516_);
lean_closure_set(v___f_3526_, 9, v___f_3525_);
lean_closure_set(v___f_3526_, 10, v___f_3524_);
v___x_3527_ = lean_apply_4(v_toBind_3518_, lean_box(0), lean_box(0), v___x_3522_, v___f_3526_);
return v___x_3527_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___boxed(lean_object* v_m_3528_, lean_object* v_inst_3529_, lean_object* v_inst_3530_, lean_object* v_inst_3531_, lean_object* v_inst_3532_, lean_object* v_inst_3533_, lean_object* v_inst_3534_, lean_object* v_inst_3535_, lean_object* v_inst_3536_, lean_object* v_f_3537_){
_start:
{
lean_object* v_res_3538_; 
v_res_3538_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps(v_m_3528_, v_inst_3529_, v_inst_3530_, v_inst_3531_, v_inst_3532_, v_inst_3533_, v_inst_3534_, v_inst_3535_, v_inst_3536_, v_f_3537_);
lean_dec_ref(v_inst_3536_);
lean_dec_ref(v_inst_3532_);
return v_res_3538_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__13(lean_object* v___x_3539_, lean_object* v_snd_3540_, lean_object* v___x_3541_, lean_object* v_toPure_3542_, lean_object* v_inst_3543_, lean_object* v_inst_3544_, lean_object* v_toBind_3545_, lean_object* v_inst_3546_, lean_object* v_toMonadRef_3547_, lean_object* v_inst_3548_, lean_object* v_inst_3549_, lean_object* v___f_3550_, lean_object* v_newHyp_3551_){
_start:
{
lean_object* v_type_3552_; lean_object* v_value_3553_; uint8_t v___x_3554_; 
v_type_3552_ = lean_ctor_get(v_newHyp_3551_, 1);
v_value_3553_ = lean_ctor_get(v_newHyp_3551_, 2);
v___x_3554_ = l_Lean_Expr_isFalse(v_type_3552_);
if (v___x_3554_ == 0)
{
lean_object* v_type_3555_; lean_object* v___f_3556_; uint8_t v___x_3557_; 
lean_dec(v___f_3550_);
v_type_3555_ = lean_ctor_get(v___x_3539_, 1);
lean_inc_ref(v_type_3555_);
lean_dec_ref(v___x_3539_);
lean_inc(v_toPure_3542_);
lean_inc(v___x_3541_);
lean_inc_ref(v_newHyp_3551_);
lean_inc(v_snd_3540_);
v___f_3556_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__6), 5, 4);
lean_closure_set(v___f_3556_, 0, v_snd_3540_);
lean_closure_set(v___f_3556_, 1, v_newHyp_3551_);
lean_closure_set(v___f_3556_, 2, v___x_3541_);
lean_closure_set(v___f_3556_, 3, v_toPure_3542_);
v___x_3557_ = lean_expr_eqv(v_type_3555_, v_type_3552_);
if (v___x_3557_ == 0)
{
lean_object* v_getInheritedTraceOptions_3558_; lean_object* v___f_3559_; lean_object* v___f_3560_; lean_object* v___f_3561_; lean_object* v___x_3562_; lean_object* v___f_3563_; lean_object* v___f_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; 
lean_inc_ref(v_type_3552_);
lean_dec_ref(v_newHyp_3551_);
lean_dec(v___x_3541_);
lean_dec(v_snd_3540_);
v_getInheritedTraceOptions_3558_ = lean_ctor_get(v_inst_3543_, 2);
lean_inc(v_getInheritedTraceOptions_3558_);
v___f_3559_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__10), 2, 1);
lean_closure_set(v___f_3559_, 0, v___f_3556_);
lean_inc_n(v_toBind_3545_, 4);
v___f_3560_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__7), 4, 3);
lean_closure_set(v___f_3560_, 0, v_inst_3544_);
lean_closure_set(v___f_3560_, 1, v_toBind_3545_);
lean_closure_set(v___f_3560_, 2, v___f_3559_);
lean_inc_ref(v___f_3560_);
v___f_3561_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__10), 2, 1);
lean_closure_set(v___f_3561_, 0, v___f_3560_);
v___x_3562_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___f_3563_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__8___boxed), 11, 10);
lean_closure_set(v___f_3563_, 0, v___f_3560_);
lean_closure_set(v___f_3563_, 1, v_type_3555_);
lean_closure_set(v___f_3563_, 2, v_type_3552_);
lean_closure_set(v___f_3563_, 3, v_inst_3546_);
lean_closure_set(v___f_3563_, 4, v_inst_3543_);
lean_closure_set(v___f_3563_, 5, v_toMonadRef_3547_);
lean_closure_set(v___f_3563_, 6, v_inst_3548_);
lean_closure_set(v___f_3563_, 7, v___x_3562_);
lean_closure_set(v___f_3563_, 8, v_toBind_3545_);
lean_closure_set(v___f_3563_, 9, v___f_3561_);
v___f_3564_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__7), 5, 4);
lean_closure_set(v___f_3564_, 0, v_inst_3549_);
lean_closure_set(v___f_3564_, 1, v_toPure_3542_);
lean_closure_set(v___f_3564_, 2, v___x_3562_);
lean_closure_set(v___f_3564_, 3, v_toBind_3545_);
v___x_3565_ = lean_apply_4(v_toBind_3545_, lean_box(0), lean_box(0), v_getInheritedTraceOptions_3558_, v___f_3564_);
v___x_3566_ = lean_apply_4(v_toBind_3545_, lean_box(0), lean_box(0), v___x_3565_, v___f_3563_);
return v___x_3566_;
}
else
{
lean_object* v___x_3567_; lean_object* v___x_3568_; 
lean_dec_ref(v___f_3556_);
lean_dec_ref(v_type_3555_);
lean_dec_ref(v_inst_3549_);
lean_dec(v_inst_3548_);
lean_dec_ref(v_toMonadRef_3547_);
lean_dec_ref(v_inst_3546_);
lean_dec(v_toBind_3545_);
lean_dec(v_inst_3544_);
lean_dec_ref(v_inst_3543_);
v___x_3567_ = lean_box(0);
v___x_3568_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__6(v_snd_3540_, v_newHyp_3551_, v___x_3541_, v_toPure_3542_, v___x_3567_);
return v___x_3568_;
}
}
else
{
lean_object* v___x_3569_; lean_object* v___x_3570_; lean_object* v___x_3571_; 
lean_inc_ref(v_value_3553_);
lean_dec_ref(v_newHyp_3551_);
lean_dec_ref(v_inst_3549_);
lean_dec(v_inst_3548_);
lean_dec_ref(v_toMonadRef_3547_);
lean_dec_ref(v_inst_3546_);
lean_dec_ref(v_inst_3543_);
lean_dec(v_toPure_3542_);
lean_dec(v___x_3541_);
lean_dec(v_snd_3540_);
lean_dec_ref(v___x_3539_);
v___x_3569_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___boxed), 13, 1);
lean_closure_set(v___x_3569_, 0, v_value_3553_);
v___x_3570_ = lean_apply_2(v_inst_3544_, lean_box(0), v___x_3569_);
v___x_3571_ = lean_apply_4(v_toBind_3545_, lean_box(0), lean_box(0), v___x_3570_, v___f_3550_);
return v___x_3571_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__0(lean_object* v___x_3572_, lean_object* v_toPure_3573_, lean_object* v_hyps_3574_, lean_object* v___x_3575_, lean_object* v_inst_3576_, lean_object* v_inst_3577_, lean_object* v_toBind_3578_, lean_object* v_inst_3579_, lean_object* v_toMonadRef_3580_, lean_object* v_inst_3581_, lean_object* v_inst_3582_, lean_object* v_f_3583_, lean_object* v___f_3584_, lean_object* v_next_3585_, lean_object* v_acc_3586_, lean_object* v_h_3587_, lean_object* v_G_3588_){
_start:
{
uint8_t v___x_3589_; 
v___x_3589_ = lean_nat_dec_lt(v_next_3585_, v___x_3572_);
if (v___x_3589_ == 0)
{
lean_object* v___x_3590_; 
lean_dec(v_G_3588_);
lean_dec(v_next_3585_);
lean_dec(v___f_3584_);
lean_dec(v_f_3583_);
lean_dec_ref(v_inst_3582_);
lean_dec(v_inst_3581_);
lean_dec_ref(v_toMonadRef_3580_);
lean_dec_ref(v_inst_3579_);
lean_dec(v_toBind_3578_);
lean_dec(v_inst_3577_);
lean_dec_ref(v_inst_3576_);
lean_dec(v___x_3575_);
v___x_3590_ = lean_apply_2(v_toPure_3573_, lean_box(0), v_acc_3586_);
return v___x_3590_;
}
else
{
lean_object* v_snd_3591_; lean_object* v___f_3592_; lean_object* v___x_3593_; lean_object* v___f_3594_; lean_object* v___x_3595_; lean_object* v___f_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; 
v_snd_3591_ = lean_ctor_get(v_acc_3586_, 1);
lean_inc_n(v_snd_3591_, 2);
lean_dec_ref(v_acc_3586_);
lean_inc(v_next_3585_);
lean_inc_n(v_toPure_3573_, 2);
v___f_3592_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__4___boxed), 4, 3);
lean_closure_set(v___f_3592_, 0, v_toPure_3573_);
lean_closure_set(v___f_3592_, 1, v_next_3585_);
lean_closure_set(v___f_3592_, 2, v_G_3588_);
v___x_3593_ = lean_box(v___x_3589_);
v___f_3594_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__5___boxed), 4, 3);
lean_closure_set(v___f_3594_, 0, v___x_3593_);
lean_closure_set(v___f_3594_, 1, v_snd_3591_);
lean_closure_set(v___f_3594_, 2, v_toPure_3573_);
v___x_3595_ = lean_array_fget_borrowed(v_hyps_3574_, v_next_3585_);
lean_dec(v_next_3585_);
lean_inc_n(v_toBind_3578_, 3);
lean_inc_n(v___x_3595_, 2);
v___f_3596_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__13), 13, 12);
lean_closure_set(v___f_3596_, 0, v___x_3595_);
lean_closure_set(v___f_3596_, 1, v_snd_3591_);
lean_closure_set(v___f_3596_, 2, v___x_3575_);
lean_closure_set(v___f_3596_, 3, v_toPure_3573_);
lean_closure_set(v___f_3596_, 4, v_inst_3576_);
lean_closure_set(v___f_3596_, 5, v_inst_3577_);
lean_closure_set(v___f_3596_, 6, v_toBind_3578_);
lean_closure_set(v___f_3596_, 7, v_inst_3579_);
lean_closure_set(v___f_3596_, 8, v_toMonadRef_3580_);
lean_closure_set(v___f_3596_, 9, v_inst_3581_);
lean_closure_set(v___f_3596_, 10, v_inst_3582_);
lean_closure_set(v___f_3596_, 11, v___f_3594_);
v___x_3597_ = lean_apply_1(v_f_3583_, v___x_3595_);
v___x_3598_ = lean_apply_4(v_toBind_3578_, lean_box(0), lean_box(0), v___x_3597_, v___f_3596_);
v___x_3599_ = lean_apply_4(v_toBind_3578_, lean_box(0), lean_box(0), v___x_3598_, v___f_3584_);
v___x_3600_ = lean_apply_4(v_toBind_3578_, lean_box(0), lean_box(0), v___x_3599_, v___f_3592_);
return v___x_3600_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__0___boxed(lean_object** _args){
lean_object* v___x_3601_ = _args[0];
lean_object* v_toPure_3602_ = _args[1];
lean_object* v_hyps_3603_ = _args[2];
lean_object* v___x_3604_ = _args[3];
lean_object* v_inst_3605_ = _args[4];
lean_object* v_inst_3606_ = _args[5];
lean_object* v_toBind_3607_ = _args[6];
lean_object* v_inst_3608_ = _args[7];
lean_object* v_toMonadRef_3609_ = _args[8];
lean_object* v_inst_3610_ = _args[9];
lean_object* v_inst_3611_ = _args[10];
lean_object* v_f_3612_ = _args[11];
lean_object* v___f_3613_ = _args[12];
lean_object* v_next_3614_ = _args[13];
lean_object* v_acc_3615_ = _args[14];
lean_object* v_h_3616_ = _args[15];
lean_object* v_G_3617_ = _args[16];
_start:
{
lean_object* v_res_3618_; 
v_res_3618_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__0(v___x_3601_, v_toPure_3602_, v_hyps_3603_, v___x_3604_, v_inst_3605_, v_inst_3606_, v_toBind_3607_, v_inst_3608_, v_toMonadRef_3609_, v_inst_3610_, v_inst_3611_, v_f_3612_, v___f_3613_, v_next_3614_, v_acc_3615_, v_h_3616_, v_G_3617_);
lean_dec_ref(v_hyps_3603_);
lean_dec(v___x_3601_);
return v_res_3618_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__1(lean_object* v_toPure_3619_, lean_object* v_inst_3620_, lean_object* v_inst_3621_, lean_object* v_toBind_3622_, lean_object* v_inst_3623_, lean_object* v_toMonadRef_3624_, lean_object* v_inst_3625_, lean_object* v_inst_3626_, lean_object* v_f_3627_, lean_object* v___f_3628_, lean_object* v___f_3629_, lean_object* v_hyps_3630_){
_start:
{
lean_object* v___x_3631_; lean_object* v_newHyps_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___f_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; 
v___x_3631_ = lean_array_get_size(v_hyps_3630_);
v_newHyps_3632_ = lean_mk_empty_array_with_capacity(v___x_3631_);
v___x_3633_ = lean_unsigned_to_nat(0u);
v___x_3634_ = lean_box(0);
lean_inc(v_toBind_3622_);
v___f_3635_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__0___boxed), 17, 13);
lean_closure_set(v___f_3635_, 0, v___x_3631_);
lean_closure_set(v___f_3635_, 1, v_toPure_3619_);
lean_closure_set(v___f_3635_, 2, v_hyps_3630_);
lean_closure_set(v___f_3635_, 3, v___x_3634_);
lean_closure_set(v___f_3635_, 4, v_inst_3620_);
lean_closure_set(v___f_3635_, 5, v_inst_3621_);
lean_closure_set(v___f_3635_, 6, v_toBind_3622_);
lean_closure_set(v___f_3635_, 7, v_inst_3623_);
lean_closure_set(v___f_3635_, 8, v_toMonadRef_3624_);
lean_closure_set(v___f_3635_, 9, v_inst_3625_);
lean_closure_set(v___f_3635_, 10, v_inst_3626_);
lean_closure_set(v___f_3635_, 11, v_f_3627_);
lean_closure_set(v___f_3635_, 12, v___f_3628_);
v___x_3636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3636_, 0, v___x_3634_);
lean_ctor_set(v___x_3636_, 1, v_newHyps_3632_);
v___x_3637_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_3635_, v___x_3633_, v___x_3636_, lean_box(0));
v___x_3638_ = lean_apply_4(v_toBind_3622_, lean_box(0), lean_box(0), v___x_3637_, v___f_3629_);
return v___x_3638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg(lean_object* v_inst_3639_, lean_object* v_inst_3640_, lean_object* v_inst_3641_, lean_object* v_inst_3642_, lean_object* v_inst_3643_, lean_object* v_inst_3644_, lean_object* v_f_3645_){
_start:
{
lean_object* v_toApplicative_3646_; lean_object* v_toBind_3647_; lean_object* v_toPure_3648_; lean_object* v_toMonadRef_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___f_3652_; lean_object* v___f_3653_; lean_object* v___f_3654_; lean_object* v___f_3655_; lean_object* v___x_3656_; 
v_toApplicative_3646_ = lean_ctor_get(v_inst_3639_, 0);
v_toBind_3647_ = lean_ctor_get(v_inst_3639_, 1);
lean_inc_n(v_toBind_3647_, 3);
v_toPure_3648_ = lean_ctor_get(v_toApplicative_3646_, 1);
lean_inc_n(v_toPure_3648_, 4);
v_toMonadRef_3649_ = lean_ctor_get(v_inst_3641_, 1);
lean_inc_ref(v_toMonadRef_3649_);
lean_dec_ref(v_inst_3641_);
v___x_3650_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed), 12, 0);
lean_inc_n(v_inst_3640_, 2);
v___x_3651_ = lean_apply_2(v_inst_3640_, lean_box(0), v___x_3650_);
v___f_3652_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3652_, 0, v_toPure_3648_);
v___f_3653_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3653_, 0, v_inst_3640_);
lean_closure_set(v___f_3653_, 1, v_toBind_3647_);
lean_closure_set(v___f_3653_, 2, v___f_3652_);
lean_closure_set(v___f_3653_, 3, v_toPure_3648_);
v___f_3654_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__3), 2, 1);
lean_closure_set(v___f_3654_, 0, v_toPure_3648_);
v___f_3655_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__1), 12, 11);
lean_closure_set(v___f_3655_, 0, v_toPure_3648_);
lean_closure_set(v___f_3655_, 1, v_inst_3642_);
lean_closure_set(v___f_3655_, 2, v_inst_3640_);
lean_closure_set(v___f_3655_, 3, v_toBind_3647_);
lean_closure_set(v___f_3655_, 4, v_inst_3639_);
lean_closure_set(v___f_3655_, 5, v_toMonadRef_3649_);
lean_closure_set(v___f_3655_, 6, v_inst_3644_);
lean_closure_set(v___f_3655_, 7, v_inst_3643_);
lean_closure_set(v___f_3655_, 8, v_f_3645_);
lean_closure_set(v___f_3655_, 9, v___f_3654_);
lean_closure_set(v___f_3655_, 10, v___f_3653_);
v___x_3656_ = lean_apply_4(v_toBind_3647_, lean_box(0), lean_box(0), v___x_3651_, v___f_3655_);
return v___x_3656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps(lean_object* v_m_3657_, lean_object* v_inst_3658_, lean_object* v_inst_3659_, lean_object* v_inst_3660_, lean_object* v_inst_3661_, lean_object* v_inst_3662_, lean_object* v_inst_3663_, lean_object* v_inst_3664_, lean_object* v_inst_3665_, lean_object* v_f_3666_){
_start:
{
lean_object* v_toApplicative_3667_; lean_object* v_toBind_3668_; lean_object* v_toPure_3669_; lean_object* v_toMonadRef_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; lean_object* v___f_3673_; lean_object* v___f_3674_; lean_object* v___f_3675_; lean_object* v___f_3676_; lean_object* v___x_3677_; 
v_toApplicative_3667_ = lean_ctor_get(v_inst_3658_, 0);
v_toBind_3668_ = lean_ctor_get(v_inst_3658_, 1);
lean_inc_n(v_toBind_3668_, 3);
v_toPure_3669_ = lean_ctor_get(v_toApplicative_3667_, 1);
lean_inc_n(v_toPure_3669_, 4);
v_toMonadRef_3670_ = lean_ctor_get(v_inst_3660_, 1);
lean_inc_ref(v_toMonadRef_3670_);
lean_dec_ref(v_inst_3660_);
v___x_3671_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed), 12, 0);
lean_inc_n(v_inst_3659_, 2);
v___x_3672_ = lean_apply_2(v_inst_3659_, lean_box(0), v___x_3671_);
v___f_3673_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3673_, 0, v_toPure_3669_);
v___f_3674_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3674_, 0, v_inst_3659_);
lean_closure_set(v___f_3674_, 1, v_toBind_3668_);
lean_closure_set(v___f_3674_, 2, v___f_3673_);
lean_closure_set(v___f_3674_, 3, v_toPure_3669_);
v___f_3675_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapIdxHyps___redArg___lam__3), 2, 1);
lean_closure_set(v___f_3675_, 0, v_toPure_3669_);
v___f_3676_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___redArg___lam__1), 12, 11);
lean_closure_set(v___f_3676_, 0, v_toPure_3669_);
lean_closure_set(v___f_3676_, 1, v_inst_3662_);
lean_closure_set(v___f_3676_, 2, v_inst_3659_);
lean_closure_set(v___f_3676_, 3, v_toBind_3668_);
lean_closure_set(v___f_3676_, 4, v_inst_3658_);
lean_closure_set(v___f_3676_, 5, v_toMonadRef_3670_);
lean_closure_set(v___f_3676_, 6, v_inst_3664_);
lean_closure_set(v___f_3676_, 7, v_inst_3663_);
lean_closure_set(v___f_3676_, 8, v_f_3666_);
lean_closure_set(v___f_3676_, 9, v___f_3675_);
lean_closure_set(v___f_3676_, 10, v___f_3674_);
v___x_3677_ = lean_apply_4(v_toBind_3668_, lean_box(0), lean_box(0), v___x_3672_, v___f_3676_);
return v___x_3677_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps___boxed(lean_object* v_m_3678_, lean_object* v_inst_3679_, lean_object* v_inst_3680_, lean_object* v_inst_3681_, lean_object* v_inst_3682_, lean_object* v_inst_3683_, lean_object* v_inst_3684_, lean_object* v_inst_3685_, lean_object* v_inst_3686_, lean_object* v_f_3687_){
_start:
{
lean_object* v_res_3688_; 
v_res_3688_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapHyps(v_m_3678_, v_inst_3679_, v_inst_3680_, v_inst_3681_, v_inst_3682_, v_inst_3683_, v_inst_3684_, v_inst_3685_, v_inst_3686_, v_f_3687_);
lean_dec_ref(v_inst_3686_);
lean_dec_ref(v_inst_3682_);
return v_res_3688_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___redArg___lam__0(lean_object* v_f_3689_, lean_object* v_x_3690_, lean_object* v___y_3691_){
_start:
{
lean_object* v___x_3692_; 
v___x_3692_ = lean_apply_1(v_f_3689_, v___y_3691_);
return v___x_3692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___redArg___lam__1(lean_object* v_toApplicative_3693_, lean_object* v_inst_3694_, lean_object* v___f_3695_, lean_object* v_hyps_3696_){
_start:
{
lean_object* v_toPure_3697_; lean_object* v___x_3698_; lean_object* v___x_3699_; lean_object* v___x_3700_; uint8_t v___x_3701_; 
v_toPure_3697_ = lean_ctor_get(v_toApplicative_3693_, 1);
lean_inc(v_toPure_3697_);
lean_dec_ref(v_toApplicative_3693_);
v___x_3698_ = lean_unsigned_to_nat(0u);
v___x_3699_ = lean_array_get_size(v_hyps_3696_);
v___x_3700_ = lean_box(0);
v___x_3701_ = lean_nat_dec_lt(v___x_3698_, v___x_3699_);
if (v___x_3701_ == 0)
{
lean_object* v___x_3702_; 
lean_dec_ref(v_hyps_3696_);
lean_dec(v___f_3695_);
lean_dec_ref(v_inst_3694_);
v___x_3702_ = lean_apply_2(v_toPure_3697_, lean_box(0), v___x_3700_);
return v___x_3702_;
}
else
{
size_t v___x_3703_; size_t v___x_3704_; lean_object* v___x_3705_; 
lean_dec(v_toPure_3697_);
v___x_3703_ = ((size_t)0ULL);
v___x_3704_ = lean_usize_of_nat(v___x_3699_);
v___x_3705_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3694_, v___f_3695_, v_hyps_3696_, v___x_3703_, v___x_3704_, v___x_3700_);
return v___x_3705_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___redArg(lean_object* v_inst_3706_, lean_object* v_inst_3707_, lean_object* v_f_3708_){
_start:
{
lean_object* v_toApplicative_3709_; lean_object* v_toBind_3710_; lean_object* v___f_3711_; lean_object* v___f_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; 
v_toApplicative_3709_ = lean_ctor_get(v_inst_3706_, 0);
lean_inc_ref(v_toApplicative_3709_);
v_toBind_3710_ = lean_ctor_get(v_inst_3706_, 1);
lean_inc(v_toBind_3710_);
v___f_3711_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3711_, 0, v_f_3708_);
v___f_3712_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___redArg___lam__1), 4, 3);
lean_closure_set(v___f_3712_, 0, v_toApplicative_3709_);
lean_closure_set(v___f_3712_, 1, v_inst_3706_);
lean_closure_set(v___f_3712_, 2, v___f_3711_);
v___x_3713_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed), 12, 0);
v___x_3714_ = lean_apply_2(v_inst_3707_, lean_box(0), v___x_3713_);
v___x_3715_ = lean_apply_4(v_toBind_3710_, lean_box(0), lean_box(0), v___x_3714_, v___f_3712_);
return v___x_3715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps(lean_object* v_m_3716_, lean_object* v_inst_3717_, lean_object* v_inst_3718_, lean_object* v_inst_3719_, lean_object* v_f_3720_){
_start:
{
lean_object* v_toApplicative_3721_; lean_object* v_toBind_3722_; lean_object* v___f_3723_; lean_object* v___f_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; 
v_toApplicative_3721_ = lean_ctor_get(v_inst_3717_, 0);
lean_inc_ref(v_toApplicative_3721_);
v_toBind_3722_ = lean_ctor_get(v_inst_3717_, 1);
lean_inc(v_toBind_3722_);
v___f_3723_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3723_, 0, v_f_3720_);
v___f_3724_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___redArg___lam__1), 4, 3);
lean_closure_set(v___f_3724_, 0, v_toApplicative_3721_);
lean_closure_set(v___f_3724_, 1, v_inst_3717_);
lean_closure_set(v___f_3724_, 2, v___f_3723_);
v___x_3725_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_getHyps___boxed), 12, 0);
v___x_3726_ = lean_apply_2(v_inst_3718_, lean_box(0), v___x_3725_);
v___x_3727_ = lean_apply_4(v_toBind_3722_, lean_box(0), lean_box(0), v___x_3726_, v___f_3724_);
return v___x_3727_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps___boxed(lean_object* v_m_3728_, lean_object* v_inst_3729_, lean_object* v_inst_3730_, lean_object* v_inst_3731_, lean_object* v_f_3732_){
_start:
{
lean_object* v_res_3733_; 
v_res_3733_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_forHyps(v_m_3728_, v_inst_3729_, v_inst_3730_, v_inst_3731_, v_f_3732_);
lean_dec_ref(v_inst_3731_);
return v_res_3733_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0(void){
_start:
{
lean_object* v___x_3734_; lean_object* v___x_3735_; 
v___x_3734_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__0);
v___x_3735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3735_, 0, v___x_3734_);
return v___x_3735_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg(uint8_t v_cacheId_3736_, lean_object* v_methods_3737_, lean_object* v_config_3738_, lean_object* v_e_3739_, lean_object* v_a_3740_, lean_object* v_a_3741_, lean_object* v_a_3742_, lean_object* v_a_3743_, lean_object* v_a_3744_, lean_object* v_a_3745_, lean_object* v_a_3746_){
_start:
{
lean_object* v___x_3748_; lean_object* v_caches_3749_; lean_object* v___x_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; lean_object* v_typeAnalysis_3756_; lean_object* v_target_3757_; lean_object* v_hypotheses_3758_; uint8_t v_didChange_3759_; lean_object* v_eprBvProblem_3760_; lean_object* v___x_3762_; uint8_t v_isShared_3763_; uint8_t v_isSharedCheck_3807_; 
v___x_3748_ = lean_st_ref_get(v_a_3740_);
v_caches_3749_ = lean_ctor_get(v___x_3748_, 0);
lean_inc_ref(v_caches_3749_);
lean_dec(v___x_3748_);
v___x_3750_ = lean_unsigned_to_nat(0u);
v___x_3751_ = l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_get(v_cacheId_3736_, v_caches_3749_);
v___x_3752_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0);
v___x_3753_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3753_, 0, v___x_3750_);
lean_ctor_set(v___x_3753_, 1, v___x_3751_);
lean_ctor_set(v___x_3753_, 2, v___x_3752_);
lean_ctor_set(v___x_3753_, 3, v___x_3752_);
v___x_3754_ = l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_set(v_cacheId_3736_, v___x_3752_, v_caches_3749_);
v___x_3755_ = lean_st_ref_take(v_a_3740_);
v_typeAnalysis_3756_ = lean_ctor_get(v___x_3755_, 1);
v_target_3757_ = lean_ctor_get(v___x_3755_, 2);
v_hypotheses_3758_ = lean_ctor_get(v___x_3755_, 3);
v_didChange_3759_ = lean_ctor_get_uint8(v___x_3755_, sizeof(void*)*5);
v_eprBvProblem_3760_ = lean_ctor_get(v___x_3755_, 4);
v_isSharedCheck_3807_ = !lean_is_exclusive(v___x_3755_);
if (v_isSharedCheck_3807_ == 0)
{
lean_object* v_unused_3808_; 
v_unused_3808_ = lean_ctor_get(v___x_3755_, 0);
lean_dec(v_unused_3808_);
v___x_3762_ = v___x_3755_;
v_isShared_3763_ = v_isSharedCheck_3807_;
goto v_resetjp_3761_;
}
else
{
lean_inc(v_eprBvProblem_3760_);
lean_inc(v_hypotheses_3758_);
lean_inc(v_target_3757_);
lean_inc(v_typeAnalysis_3756_);
lean_dec(v___x_3755_);
v___x_3762_ = lean_box(0);
v_isShared_3763_ = v_isSharedCheck_3807_;
goto v_resetjp_3761_;
}
v_resetjp_3761_:
{
lean_object* v___x_3765_; 
if (v_isShared_3763_ == 0)
{
lean_ctor_set(v___x_3762_, 0, v___x_3754_);
v___x_3765_ = v___x_3762_;
goto v_reusejp_3764_;
}
else
{
lean_object* v_reuseFailAlloc_3806_; 
v_reuseFailAlloc_3806_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3806_, 0, v___x_3754_);
lean_ctor_set(v_reuseFailAlloc_3806_, 1, v_typeAnalysis_3756_);
lean_ctor_set(v_reuseFailAlloc_3806_, 2, v_target_3757_);
lean_ctor_set(v_reuseFailAlloc_3806_, 3, v_hypotheses_3758_);
lean_ctor_set(v_reuseFailAlloc_3806_, 4, v_eprBvProblem_3760_);
lean_ctor_set_uint8(v_reuseFailAlloc_3806_, sizeof(void*)*5, v_didChange_3759_);
v___x_3765_ = v_reuseFailAlloc_3806_;
goto v_reusejp_3764_;
}
v_reusejp_3764_:
{
lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; 
v___x_3766_ = lean_st_ref_put(v_a_3740_, v___x_3765_);
v___x_3767_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_3767_, 0, v_e_3739_);
v___x_3768_ = l_Lean_Meta_Sym_Simp_SimpM_run___redArg(v___x_3767_, v_methods_3737_, v_config_3738_, v___x_3753_, v_a_3741_, v_a_3742_, v_a_3743_, v_a_3744_, v_a_3745_, v_a_3746_);
if (lean_obj_tag(v___x_3768_) == 0)
{
lean_object* v_a_3769_; lean_object* v___x_3771_; uint8_t v_isShared_3772_; uint8_t v_isSharedCheck_3797_; 
v_a_3769_ = lean_ctor_get(v___x_3768_, 0);
v_isSharedCheck_3797_ = !lean_is_exclusive(v___x_3768_);
if (v_isSharedCheck_3797_ == 0)
{
v___x_3771_ = v___x_3768_;
v_isShared_3772_ = v_isSharedCheck_3797_;
goto v_resetjp_3770_;
}
else
{
lean_inc(v_a_3769_);
lean_dec(v___x_3768_);
v___x_3771_ = lean_box(0);
v_isShared_3772_ = v_isSharedCheck_3797_;
goto v_resetjp_3770_;
}
v_resetjp_3770_:
{
lean_object* v_fst_3773_; lean_object* v_snd_3774_; lean_object* v___x_3775_; lean_object* v_caches_3776_; lean_object* v_persistentCache_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; lean_object* v_typeAnalysis_3780_; lean_object* v_target_3781_; lean_object* v_hypotheses_3782_; uint8_t v_didChange_3783_; lean_object* v_eprBvProblem_3784_; lean_object* v___x_3786_; uint8_t v_isShared_3787_; uint8_t v_isSharedCheck_3795_; 
v_fst_3773_ = lean_ctor_get(v_a_3769_, 0);
lean_inc(v_fst_3773_);
v_snd_3774_ = lean_ctor_get(v_a_3769_, 1);
lean_inc(v_snd_3774_);
lean_dec(v_a_3769_);
v___x_3775_ = lean_st_ref_get(v_a_3740_);
v_caches_3776_ = lean_ctor_get(v___x_3775_, 0);
lean_inc_ref(v_caches_3776_);
lean_dec(v___x_3775_);
v_persistentCache_3777_ = lean_ctor_get(v_snd_3774_, 1);
lean_inc_ref(v_persistentCache_3777_);
lean_dec(v_snd_3774_);
v___x_3778_ = l_Lean_Meta_Tactic_BVDecide_Normalize_SimpCacheId_set(v_cacheId_3736_, v_persistentCache_3777_, v_caches_3776_);
v___x_3779_ = lean_st_ref_take(v_a_3740_);
v_typeAnalysis_3780_ = lean_ctor_get(v___x_3779_, 1);
v_target_3781_ = lean_ctor_get(v___x_3779_, 2);
v_hypotheses_3782_ = lean_ctor_get(v___x_3779_, 3);
v_didChange_3783_ = lean_ctor_get_uint8(v___x_3779_, sizeof(void*)*5);
v_eprBvProblem_3784_ = lean_ctor_get(v___x_3779_, 4);
v_isSharedCheck_3795_ = !lean_is_exclusive(v___x_3779_);
if (v_isSharedCheck_3795_ == 0)
{
lean_object* v_unused_3796_; 
v_unused_3796_ = lean_ctor_get(v___x_3779_, 0);
lean_dec(v_unused_3796_);
v___x_3786_ = v___x_3779_;
v_isShared_3787_ = v_isSharedCheck_3795_;
goto v_resetjp_3785_;
}
else
{
lean_inc(v_eprBvProblem_3784_);
lean_inc(v_hypotheses_3782_);
lean_inc(v_target_3781_);
lean_inc(v_typeAnalysis_3780_);
lean_dec(v___x_3779_);
v___x_3786_ = lean_box(0);
v_isShared_3787_ = v_isSharedCheck_3795_;
goto v_resetjp_3785_;
}
v_resetjp_3785_:
{
lean_object* v___x_3789_; 
if (v_isShared_3787_ == 0)
{
lean_ctor_set(v___x_3786_, 0, v___x_3778_);
v___x_3789_ = v___x_3786_;
goto v_reusejp_3788_;
}
else
{
lean_object* v_reuseFailAlloc_3794_; 
v_reuseFailAlloc_3794_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3794_, 0, v___x_3778_);
lean_ctor_set(v_reuseFailAlloc_3794_, 1, v_typeAnalysis_3780_);
lean_ctor_set(v_reuseFailAlloc_3794_, 2, v_target_3781_);
lean_ctor_set(v_reuseFailAlloc_3794_, 3, v_hypotheses_3782_);
lean_ctor_set(v_reuseFailAlloc_3794_, 4, v_eprBvProblem_3784_);
lean_ctor_set_uint8(v_reuseFailAlloc_3794_, sizeof(void*)*5, v_didChange_3783_);
v___x_3789_ = v_reuseFailAlloc_3794_;
goto v_reusejp_3788_;
}
v_reusejp_3788_:
{
lean_object* v___x_3790_; lean_object* v___x_3792_; 
v___x_3790_ = lean_st_ref_put(v_a_3740_, v___x_3789_);
if (v_isShared_3772_ == 0)
{
lean_ctor_set(v___x_3771_, 0, v_fst_3773_);
v___x_3792_ = v___x_3771_;
goto v_reusejp_3791_;
}
else
{
lean_object* v_reuseFailAlloc_3793_; 
v_reuseFailAlloc_3793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3793_, 0, v_fst_3773_);
v___x_3792_ = v_reuseFailAlloc_3793_;
goto v_reusejp_3791_;
}
v_reusejp_3791_:
{
return v___x_3792_;
}
}
}
}
}
else
{
lean_object* v_a_3798_; lean_object* v___x_3800_; uint8_t v_isShared_3801_; uint8_t v_isSharedCheck_3805_; 
v_a_3798_ = lean_ctor_get(v___x_3768_, 0);
v_isSharedCheck_3805_ = !lean_is_exclusive(v___x_3768_);
if (v_isSharedCheck_3805_ == 0)
{
v___x_3800_ = v___x_3768_;
v_isShared_3801_ = v_isSharedCheck_3805_;
goto v_resetjp_3799_;
}
else
{
lean_inc(v_a_3798_);
lean_dec(v___x_3768_);
v___x_3800_ = lean_box(0);
v_isShared_3801_ = v_isSharedCheck_3805_;
goto v_resetjp_3799_;
}
v_resetjp_3799_:
{
lean_object* v___x_3803_; 
if (v_isShared_3801_ == 0)
{
v___x_3803_ = v___x_3800_;
goto v_reusejp_3802_;
}
else
{
lean_object* v_reuseFailAlloc_3804_; 
v_reuseFailAlloc_3804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3804_, 0, v_a_3798_);
v___x_3803_ = v_reuseFailAlloc_3804_;
goto v_reusejp_3802_;
}
v_reusejp_3802_:
{
return v___x_3803_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___boxed(lean_object* v_cacheId_3809_, lean_object* v_methods_3810_, lean_object* v_config_3811_, lean_object* v_e_3812_, lean_object* v_a_3813_, lean_object* v_a_3814_, lean_object* v_a_3815_, lean_object* v_a_3816_, lean_object* v_a_3817_, lean_object* v_a_3818_, lean_object* v_a_3819_, lean_object* v_a_3820_){
_start:
{
uint8_t v_cacheId_boxed_3821_; lean_object* v_res_3822_; 
v_cacheId_boxed_3821_ = lean_unbox(v_cacheId_3809_);
v_res_3822_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg(v_cacheId_boxed_3821_, v_methods_3810_, v_config_3811_, v_e_3812_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_, v_a_3817_, v_a_3818_, v_a_3819_);
lean_dec(v_a_3819_);
lean_dec_ref(v_a_3818_);
lean_dec(v_a_3817_);
lean_dec_ref(v_a_3816_);
lean_dec(v_a_3815_);
lean_dec_ref(v_a_3814_);
lean_dec(v_a_3813_);
return v_res_3822_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr(uint8_t v_cacheId_3823_, lean_object* v_methods_3824_, lean_object* v_config_3825_, lean_object* v_e_3826_, lean_object* v_a_3827_, lean_object* v_a_3828_, lean_object* v_a_3829_, lean_object* v_a_3830_, lean_object* v_a_3831_, lean_object* v_a_3832_, lean_object* v_a_3833_, lean_object* v_a_3834_, lean_object* v_a_3835_, lean_object* v_a_3836_, lean_object* v_a_3837_){
_start:
{
lean_object* v___x_3839_; 
v___x_3839_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg(v_cacheId_3823_, v_methods_3824_, v_config_3825_, v_e_3826_, v_a_3828_, v_a_3832_, v_a_3833_, v_a_3834_, v_a_3835_, v_a_3836_, v_a_3837_);
return v___x_3839_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___boxed(lean_object* v_cacheId_3840_, lean_object* v_methods_3841_, lean_object* v_config_3842_, lean_object* v_e_3843_, lean_object* v_a_3844_, lean_object* v_a_3845_, lean_object* v_a_3846_, lean_object* v_a_3847_, lean_object* v_a_3848_, lean_object* v_a_3849_, lean_object* v_a_3850_, lean_object* v_a_3851_, lean_object* v_a_3852_, lean_object* v_a_3853_, lean_object* v_a_3854_, lean_object* v_a_3855_){
_start:
{
uint8_t v_cacheId_boxed_3856_; lean_object* v_res_3857_; 
v_cacheId_boxed_3856_ = lean_unbox(v_cacheId_3840_);
v_res_3857_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr(v_cacheId_boxed_3856_, v_methods_3841_, v_config_3842_, v_e_3843_, v_a_3844_, v_a_3845_, v_a_3846_, v_a_3847_, v_a_3848_, v_a_3849_, v_a_3850_, v_a_3851_, v_a_3852_, v_a_3853_, v_a_3854_);
lean_dec(v_a_3854_);
lean_dec_ref(v_a_3853_);
lean_dec(v_a_3852_);
lean_dec_ref(v_a_3851_);
lean_dec(v_a_3850_);
lean_dec_ref(v_a_3849_);
lean_dec(v_a_3848_);
lean_dec_ref(v_a_3847_);
lean_dec(v_a_3846_);
lean_dec(v_a_3845_);
lean_dec_ref(v_a_3844_);
return v_res_3857_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg(uint8_t v_cacheId_3858_, lean_object* v_methods_3859_, lean_object* v_config_3860_, lean_object* v_hyp_3861_, lean_object* v_a_3862_, lean_object* v_a_3863_, lean_object* v_a_3864_, lean_object* v_a_3865_, lean_object* v_a_3866_, lean_object* v_a_3867_, lean_object* v_a_3868_){
_start:
{
lean_object* v_type_3870_; lean_object* v___x_3871_; 
v_type_3870_ = lean_ctor_get(v_hyp_3861_, 1);
lean_inc_ref(v_type_3870_);
v___x_3871_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg(v_cacheId_3858_, v_methods_3859_, v_config_3860_, v_type_3870_, v_a_3862_, v_a_3863_, v_a_3864_, v_a_3865_, v_a_3866_, v_a_3867_, v_a_3868_);
if (lean_obj_tag(v___x_3871_) == 0)
{
lean_object* v_a_3872_; lean_object* v___x_3873_; 
v_a_3872_ = lean_ctor_get(v___x_3871_, 0);
lean_inc(v_a_3872_);
lean_dec_ref_known(v___x_3871_, 1);
v___x_3873_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v_hyp_3861_, v_a_3872_, v_a_3864_, v_a_3865_, v_a_3866_, v_a_3867_, v_a_3868_);
return v___x_3873_;
}
else
{
lean_object* v_a_3874_; lean_object* v___x_3876_; uint8_t v_isShared_3877_; uint8_t v_isSharedCheck_3881_; 
lean_dec_ref(v_hyp_3861_);
v_a_3874_ = lean_ctor_get(v___x_3871_, 0);
v_isSharedCheck_3881_ = !lean_is_exclusive(v___x_3871_);
if (v_isSharedCheck_3881_ == 0)
{
v___x_3876_ = v___x_3871_;
v_isShared_3877_ = v_isSharedCheck_3881_;
goto v_resetjp_3875_;
}
else
{
lean_inc(v_a_3874_);
lean_dec(v___x_3871_);
v___x_3876_ = lean_box(0);
v_isShared_3877_ = v_isSharedCheck_3881_;
goto v_resetjp_3875_;
}
v_resetjp_3875_:
{
lean_object* v___x_3879_; 
if (v_isShared_3877_ == 0)
{
v___x_3879_ = v___x_3876_;
goto v_reusejp_3878_;
}
else
{
lean_object* v_reuseFailAlloc_3880_; 
v_reuseFailAlloc_3880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3880_, 0, v_a_3874_);
v___x_3879_ = v_reuseFailAlloc_3880_;
goto v_reusejp_3878_;
}
v_reusejp_3878_:
{
return v___x_3879_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg___boxed(lean_object* v_cacheId_3882_, lean_object* v_methods_3883_, lean_object* v_config_3884_, lean_object* v_hyp_3885_, lean_object* v_a_3886_, lean_object* v_a_3887_, lean_object* v_a_3888_, lean_object* v_a_3889_, lean_object* v_a_3890_, lean_object* v_a_3891_, lean_object* v_a_3892_, lean_object* v_a_3893_){
_start:
{
uint8_t v_cacheId_boxed_3894_; lean_object* v_res_3895_; 
v_cacheId_boxed_3894_ = lean_unbox(v_cacheId_3882_);
v_res_3895_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg(v_cacheId_boxed_3894_, v_methods_3883_, v_config_3884_, v_hyp_3885_, v_a_3886_, v_a_3887_, v_a_3888_, v_a_3889_, v_a_3890_, v_a_3891_, v_a_3892_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp(uint8_t v_cacheId_3896_, lean_object* v_methods_3897_, lean_object* v_config_3898_, lean_object* v_hyp_3899_, lean_object* v_a_3900_, lean_object* v_a_3901_, lean_object* v_a_3902_, lean_object* v_a_3903_, lean_object* v_a_3904_, lean_object* v_a_3905_, lean_object* v_a_3906_, lean_object* v_a_3907_, lean_object* v_a_3908_, lean_object* v_a_3909_, lean_object* v_a_3910_){
_start:
{
lean_object* v___x_3912_; 
v___x_3912_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg(v_cacheId_3896_, v_methods_3897_, v_config_3898_, v_hyp_3899_, v_a_3901_, v_a_3905_, v_a_3906_, v_a_3907_, v_a_3908_, v_a_3909_, v_a_3910_);
return v___x_3912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___boxed(lean_object* v_cacheId_3913_, lean_object* v_methods_3914_, lean_object* v_config_3915_, lean_object* v_hyp_3916_, lean_object* v_a_3917_, lean_object* v_a_3918_, lean_object* v_a_3919_, lean_object* v_a_3920_, lean_object* v_a_3921_, lean_object* v_a_3922_, lean_object* v_a_3923_, lean_object* v_a_3924_, lean_object* v_a_3925_, lean_object* v_a_3926_, lean_object* v_a_3927_, lean_object* v_a_3928_){
_start:
{
uint8_t v_cacheId_boxed_3929_; lean_object* v_res_3930_; 
v_cacheId_boxed_3929_ = lean_unbox(v_cacheId_3913_);
v_res_3930_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp(v_cacheId_boxed_3929_, v_methods_3914_, v_config_3915_, v_hyp_3916_, v_a_3917_, v_a_3918_, v_a_3919_, v_a_3920_, v_a_3921_, v_a_3922_, v_a_3923_, v_a_3924_, v_a_3925_, v_a_3926_, v_a_3927_);
lean_dec(v_a_3927_);
lean_dec_ref(v_a_3926_);
lean_dec(v_a_3925_);
lean_dec_ref(v_a_3924_);
lean_dec(v_a_3923_);
lean_dec_ref(v_a_3922_);
lean_dec(v_a_3921_);
lean_dec_ref(v_a_3920_);
lean_dec(v_a_3919_);
lean_dec(v_a_3918_);
lean_dec_ref(v_a_3917_);
return v_res_3930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(uint8_t v_cacheId_3931_, lean_object* v_methods_3932_, lean_object* v_config_3933_, lean_object* v_hyp_3934_, lean_object* v_a_3935_, lean_object* v_a_3936_, lean_object* v_a_3937_, lean_object* v_a_3938_, lean_object* v_a_3939_, lean_object* v_a_3940_, lean_object* v_a_3941_){
_start:
{
lean_object* v___x_3943_; lean_object* v_caches_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v_typeAnalysis_3951_; lean_object* v_target_3952_; lean_object* v_hypotheses_3953_; uint8_t v_didChange_3954_; lean_object* v_eprBvProblem_3955_; lean_object* v___x_3957_; uint8_t v_isShared_3958_; uint8_t v_isSharedCheck_3997_; 
v___x_3943_ = lean_st_ref_get(v_a_3935_);
v_caches_3944_ = lean_ctor_get(v___x_3943_, 0);
lean_inc_ref(v_caches_3944_);
lean_dec(v___x_3943_);
v___x_3945_ = lean_unsigned_to_nat(0u);
v___x_3946_ = l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_get(v_cacheId_3931_, v_caches_3944_);
v___x_3947_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1);
v___x_3948_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3948_, 0, v___x_3945_);
lean_ctor_set(v___x_3948_, 1, v___x_3946_);
lean_ctor_set(v___x_3948_, 2, v___x_3947_);
v___x_3949_ = l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_set(v_cacheId_3931_, v___x_3947_, v_caches_3944_);
v___x_3950_ = lean_st_ref_take(v_a_3935_);
v_typeAnalysis_3951_ = lean_ctor_get(v___x_3950_, 1);
v_target_3952_ = lean_ctor_get(v___x_3950_, 2);
v_hypotheses_3953_ = lean_ctor_get(v___x_3950_, 3);
v_didChange_3954_ = lean_ctor_get_uint8(v___x_3950_, sizeof(void*)*5);
v_eprBvProblem_3955_ = lean_ctor_get(v___x_3950_, 4);
v_isSharedCheck_3997_ = !lean_is_exclusive(v___x_3950_);
if (v_isSharedCheck_3997_ == 0)
{
lean_object* v_unused_3998_; 
v_unused_3998_ = lean_ctor_get(v___x_3950_, 0);
lean_dec(v_unused_3998_);
v___x_3957_ = v___x_3950_;
v_isShared_3958_ = v_isSharedCheck_3997_;
goto v_resetjp_3956_;
}
else
{
lean_inc(v_eprBvProblem_3955_);
lean_inc(v_hypotheses_3953_);
lean_inc(v_target_3952_);
lean_inc(v_typeAnalysis_3951_);
lean_dec(v___x_3950_);
v___x_3957_ = lean_box(0);
v_isShared_3958_ = v_isSharedCheck_3997_;
goto v_resetjp_3956_;
}
v_resetjp_3956_:
{
lean_object* v___x_3960_; 
if (v_isShared_3958_ == 0)
{
lean_ctor_set(v___x_3957_, 0, v___x_3949_);
v___x_3960_ = v___x_3957_;
goto v_reusejp_3959_;
}
else
{
lean_object* v_reuseFailAlloc_3996_; 
v_reuseFailAlloc_3996_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3996_, 0, v___x_3949_);
lean_ctor_set(v_reuseFailAlloc_3996_, 1, v_typeAnalysis_3951_);
lean_ctor_set(v_reuseFailAlloc_3996_, 2, v_target_3952_);
lean_ctor_set(v_reuseFailAlloc_3996_, 3, v_hypotheses_3953_);
lean_ctor_set(v_reuseFailAlloc_3996_, 4, v_eprBvProblem_3955_);
lean_ctor_set_uint8(v_reuseFailAlloc_3996_, sizeof(void*)*5, v_didChange_3954_);
v___x_3960_ = v_reuseFailAlloc_3996_;
goto v_reusejp_3959_;
}
v_reusejp_3959_:
{
lean_object* v___x_3961_; lean_object* v_type_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; 
v___x_3961_ = lean_st_ref_put(v_a_3935_, v___x_3960_);
v_type_3962_ = lean_ctor_get(v_hyp_3934_, 1);
lean_inc_ref(v_type_3962_);
v___x_3963_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_DSimp_dsimp___boxed), 11, 1);
lean_closure_set(v___x_3963_, 0, v_type_3962_);
v___x_3964_ = l_Lean_Meta_Sym_DSimp_DSimpM_run___redArg(v___x_3963_, v_methods_3932_, v_config_3933_, v___x_3948_, v_a_3936_, v_a_3937_, v_a_3938_, v_a_3939_, v_a_3940_, v_a_3941_);
if (lean_obj_tag(v___x_3964_) == 0)
{
lean_object* v_a_3965_; lean_object* v_fst_3966_; lean_object* v_snd_3967_; lean_object* v___x_3968_; lean_object* v_caches_3969_; lean_object* v_cache_3970_; lean_object* v___x_3971_; lean_object* v___x_3972_; lean_object* v_typeAnalysis_3973_; lean_object* v_target_3974_; lean_object* v_hypotheses_3975_; uint8_t v_didChange_3976_; lean_object* v_eprBvProblem_3977_; lean_object* v___x_3979_; uint8_t v_isShared_3980_; uint8_t v_isSharedCheck_3986_; 
v_a_3965_ = lean_ctor_get(v___x_3964_, 0);
lean_inc(v_a_3965_);
lean_dec_ref_known(v___x_3964_, 1);
v_fst_3966_ = lean_ctor_get(v_a_3965_, 0);
lean_inc(v_fst_3966_);
v_snd_3967_ = lean_ctor_get(v_a_3965_, 1);
lean_inc(v_snd_3967_);
lean_dec(v_a_3965_);
v___x_3968_ = lean_st_ref_get(v_a_3935_);
v_caches_3969_ = lean_ctor_get(v___x_3968_, 0);
lean_inc_ref(v_caches_3969_);
lean_dec(v___x_3968_);
v_cache_3970_ = lean_ctor_get(v_snd_3967_, 1);
lean_inc_ref(v_cache_3970_);
lean_dec(v_snd_3967_);
v___x_3971_ = l_Lean_Meta_Tactic_BVDecide_Normalize_DSimpCacheId_set(v_cacheId_3931_, v_cache_3970_, v_caches_3969_);
v___x_3972_ = lean_st_ref_take(v_a_3935_);
v_typeAnalysis_3973_ = lean_ctor_get(v___x_3972_, 1);
v_target_3974_ = lean_ctor_get(v___x_3972_, 2);
v_hypotheses_3975_ = lean_ctor_get(v___x_3972_, 3);
v_didChange_3976_ = lean_ctor_get_uint8(v___x_3972_, sizeof(void*)*5);
v_eprBvProblem_3977_ = lean_ctor_get(v___x_3972_, 4);
v_isSharedCheck_3986_ = !lean_is_exclusive(v___x_3972_);
if (v_isSharedCheck_3986_ == 0)
{
lean_object* v_unused_3987_; 
v_unused_3987_ = lean_ctor_get(v___x_3972_, 0);
lean_dec(v_unused_3987_);
v___x_3979_ = v___x_3972_;
v_isShared_3980_ = v_isSharedCheck_3986_;
goto v_resetjp_3978_;
}
else
{
lean_inc(v_eprBvProblem_3977_);
lean_inc(v_hypotheses_3975_);
lean_inc(v_target_3974_);
lean_inc(v_typeAnalysis_3973_);
lean_dec(v___x_3972_);
v___x_3979_ = lean_box(0);
v_isShared_3980_ = v_isSharedCheck_3986_;
goto v_resetjp_3978_;
}
v_resetjp_3978_:
{
lean_object* v___x_3982_; 
if (v_isShared_3980_ == 0)
{
lean_ctor_set(v___x_3979_, 0, v___x_3971_);
v___x_3982_ = v___x_3979_;
goto v_reusejp_3981_;
}
else
{
lean_object* v_reuseFailAlloc_3985_; 
v_reuseFailAlloc_3985_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3985_, 0, v___x_3971_);
lean_ctor_set(v_reuseFailAlloc_3985_, 1, v_typeAnalysis_3973_);
lean_ctor_set(v_reuseFailAlloc_3985_, 2, v_target_3974_);
lean_ctor_set(v_reuseFailAlloc_3985_, 3, v_hypotheses_3975_);
lean_ctor_set(v_reuseFailAlloc_3985_, 4, v_eprBvProblem_3977_);
lean_ctor_set_uint8(v_reuseFailAlloc_3985_, sizeof(void*)*5, v_didChange_3976_);
v___x_3982_ = v_reuseFailAlloc_3985_;
goto v_reusejp_3981_;
}
v_reusejp_3981_:
{
lean_object* v___x_3983_; lean_object* v___x_3984_; 
v___x_3983_ = lean_st_ref_put(v_a_3935_, v___x_3982_);
v___x_3984_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___redArg(v_hyp_3934_, v_fst_3966_);
lean_dec(v_fst_3966_);
return v___x_3984_;
}
}
}
else
{
lean_object* v_a_3988_; lean_object* v___x_3990_; uint8_t v_isShared_3991_; uint8_t v_isSharedCheck_3995_; 
lean_dec_ref(v_hyp_3934_);
v_a_3988_ = lean_ctor_get(v___x_3964_, 0);
v_isSharedCheck_3995_ = !lean_is_exclusive(v___x_3964_);
if (v_isSharedCheck_3995_ == 0)
{
v___x_3990_ = v___x_3964_;
v_isShared_3991_ = v_isSharedCheck_3995_;
goto v_resetjp_3989_;
}
else
{
lean_inc(v_a_3988_);
lean_dec(v___x_3964_);
v___x_3990_ = lean_box(0);
v_isShared_3991_ = v_isSharedCheck_3995_;
goto v_resetjp_3989_;
}
v_resetjp_3989_:
{
lean_object* v___x_3993_; 
if (v_isShared_3991_ == 0)
{
v___x_3993_ = v___x_3990_;
goto v_reusejp_3992_;
}
else
{
lean_object* v_reuseFailAlloc_3994_; 
v_reuseFailAlloc_3994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3994_, 0, v_a_3988_);
v___x_3993_ = v_reuseFailAlloc_3994_;
goto v_reusejp_3992_;
}
v_reusejp_3992_:
{
return v___x_3993_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg___boxed(lean_object* v_cacheId_3999_, lean_object* v_methods_4000_, lean_object* v_config_4001_, lean_object* v_hyp_4002_, lean_object* v_a_4003_, lean_object* v_a_4004_, lean_object* v_a_4005_, lean_object* v_a_4006_, lean_object* v_a_4007_, lean_object* v_a_4008_, lean_object* v_a_4009_, lean_object* v_a_4010_){
_start:
{
uint8_t v_cacheId_boxed_4011_; lean_object* v_res_4012_; 
v_cacheId_boxed_4011_ = lean_unbox(v_cacheId_3999_);
v_res_4012_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(v_cacheId_boxed_4011_, v_methods_4000_, v_config_4001_, v_hyp_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_);
lean_dec(v_a_4009_);
lean_dec_ref(v_a_4008_);
lean_dec(v_a_4007_);
lean_dec_ref(v_a_4006_);
lean_dec(v_a_4005_);
lean_dec_ref(v_a_4004_);
lean_dec(v_a_4003_);
return v_res_4012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp(uint8_t v_cacheId_4013_, lean_object* v_methods_4014_, lean_object* v_config_4015_, lean_object* v_hyp_4016_, lean_object* v_a_4017_, lean_object* v_a_4018_, lean_object* v_a_4019_, lean_object* v_a_4020_, lean_object* v_a_4021_, lean_object* v_a_4022_, lean_object* v_a_4023_, lean_object* v_a_4024_, lean_object* v_a_4025_, lean_object* v_a_4026_, lean_object* v_a_4027_){
_start:
{
lean_object* v___x_4029_; 
v___x_4029_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(v_cacheId_4013_, v_methods_4014_, v_config_4015_, v_hyp_4016_, v_a_4018_, v_a_4022_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_);
return v___x_4029_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___boxed(lean_object* v_cacheId_4030_, lean_object* v_methods_4031_, lean_object* v_config_4032_, lean_object* v_hyp_4033_, lean_object* v_a_4034_, lean_object* v_a_4035_, lean_object* v_a_4036_, lean_object* v_a_4037_, lean_object* v_a_4038_, lean_object* v_a_4039_, lean_object* v_a_4040_, lean_object* v_a_4041_, lean_object* v_a_4042_, lean_object* v_a_4043_, lean_object* v_a_4044_, lean_object* v_a_4045_){
_start:
{
uint8_t v_cacheId_boxed_4046_; lean_object* v_res_4047_; 
v_cacheId_boxed_4046_ = lean_unbox(v_cacheId_4030_);
v_res_4047_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp(v_cacheId_boxed_4046_, v_methods_4031_, v_config_4032_, v_hyp_4033_, v_a_4034_, v_a_4035_, v_a_4036_, v_a_4037_, v_a_4038_, v_a_4039_, v_a_4040_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_);
lean_dec(v_a_4044_);
lean_dec_ref(v_a_4043_);
lean_dec(v_a_4042_);
lean_dec_ref(v_a_4041_);
lean_dec(v_a_4040_);
lean_dec_ref(v_a_4039_);
lean_dec(v_a_4038_);
lean_dec_ref(v_a_4037_);
lean_dec(v_a_4036_);
lean_dec(v_a_4035_);
lean_dec_ref(v_a_4034_);
return v_res_4047_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0(lean_object* v_snd_4048_, lean_object* v_a_4049_, lean_object* v___x_4050_, lean_object* v_____r_4051_, lean_object* v___y_4052_, lean_object* v___y_4053_, lean_object* v___y_4054_, lean_object* v___y_4055_, lean_object* v___y_4056_, lean_object* v___y_4057_, lean_object* v___y_4058_, lean_object* v___y_4059_, lean_object* v___y_4060_, lean_object* v___y_4061_, lean_object* v___y_4062_){
_start:
{
lean_object* v___x_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; lean_object* v___x_4067_; 
v___x_4064_ = lean_array_push(v_snd_4048_, v_a_4049_);
v___x_4065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4065_, 0, v___x_4050_);
lean_ctor_set(v___x_4065_, 1, v___x_4064_);
v___x_4066_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4066_, 0, v___x_4065_);
v___x_4067_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4067_, 0, v___x_4066_);
return v___x_4067_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0___boxed(lean_object* v_snd_4068_, lean_object* v_a_4069_, lean_object* v___x_4070_, lean_object* v_____r_4071_, lean_object* v___y_4072_, lean_object* v___y_4073_, lean_object* v___y_4074_, lean_object* v___y_4075_, lean_object* v___y_4076_, lean_object* v___y_4077_, lean_object* v___y_4078_, lean_object* v___y_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_, lean_object* v___y_4082_, lean_object* v___y_4083_){
_start:
{
lean_object* v_res_4084_; 
v_res_4084_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0(v_snd_4068_, v_a_4069_, v___x_4070_, v_____r_4071_, v___y_4072_, v___y_4073_, v___y_4074_, v___y_4075_, v___y_4076_, v___y_4077_, v___y_4078_, v___y_4079_, v___y_4080_, v___y_4081_, v___y_4082_);
lean_dec(v___y_4082_);
lean_dec_ref(v___y_4081_);
lean_dec(v___y_4080_);
lean_dec_ref(v___y_4079_);
lean_dec(v___y_4078_);
lean_dec_ref(v___y_4077_);
lean_dec(v___y_4076_);
lean_dec_ref(v___y_4075_);
lean_dec(v___y_4074_);
lean_dec(v___y_4073_);
lean_dec_ref(v___y_4072_);
return v_res_4084_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1(uint8_t v___x_4085_, lean_object* v___f_4086_, lean_object* v_____r_4087_, lean_object* v___y_4088_, lean_object* v___y_4089_, lean_object* v___y_4090_, lean_object* v___y_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_, lean_object* v___y_4094_, lean_object* v___y_4095_, lean_object* v___y_4096_, lean_object* v___y_4097_, lean_object* v___y_4098_){
_start:
{
lean_object* v___x_4100_; lean_object* v_caches_4101_; lean_object* v_typeAnalysis_4102_; lean_object* v_target_4103_; lean_object* v_hypotheses_4104_; lean_object* v_eprBvProblem_4105_; lean_object* v___x_4107_; uint8_t v_isShared_4108_; uint8_t v_isSharedCheck_4115_; 
v___x_4100_ = lean_st_ref_take(v___y_4089_);
v_caches_4101_ = lean_ctor_get(v___x_4100_, 0);
v_typeAnalysis_4102_ = lean_ctor_get(v___x_4100_, 1);
v_target_4103_ = lean_ctor_get(v___x_4100_, 2);
v_hypotheses_4104_ = lean_ctor_get(v___x_4100_, 3);
v_eprBvProblem_4105_ = lean_ctor_get(v___x_4100_, 4);
v_isSharedCheck_4115_ = !lean_is_exclusive(v___x_4100_);
if (v_isSharedCheck_4115_ == 0)
{
v___x_4107_ = v___x_4100_;
v_isShared_4108_ = v_isSharedCheck_4115_;
goto v_resetjp_4106_;
}
else
{
lean_inc(v_eprBvProblem_4105_);
lean_inc(v_hypotheses_4104_);
lean_inc(v_target_4103_);
lean_inc(v_typeAnalysis_4102_);
lean_inc(v_caches_4101_);
lean_dec(v___x_4100_);
v___x_4107_ = lean_box(0);
v_isShared_4108_ = v_isSharedCheck_4115_;
goto v_resetjp_4106_;
}
v_resetjp_4106_:
{
lean_object* v___x_4109_; lean_object* v___x_4111_; 
v___x_4109_ = lean_box(0);
if (v_isShared_4108_ == 0)
{
v___x_4111_ = v___x_4107_;
goto v_reusejp_4110_;
}
else
{
lean_object* v_reuseFailAlloc_4114_; 
v_reuseFailAlloc_4114_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4114_, 0, v_caches_4101_);
lean_ctor_set(v_reuseFailAlloc_4114_, 1, v_typeAnalysis_4102_);
lean_ctor_set(v_reuseFailAlloc_4114_, 2, v_target_4103_);
lean_ctor_set(v_reuseFailAlloc_4114_, 3, v_hypotheses_4104_);
lean_ctor_set(v_reuseFailAlloc_4114_, 4, v_eprBvProblem_4105_);
v___x_4111_ = v_reuseFailAlloc_4114_;
goto v_reusejp_4110_;
}
v_reusejp_4110_:
{
lean_object* v___x_4112_; lean_object* v___x_4113_; 
lean_ctor_set_uint8(v___x_4111_, sizeof(void*)*5, v___x_4085_);
v___x_4112_ = lean_st_ref_put(v___y_4089_, v___x_4111_);
lean_inc(v___y_4098_);
lean_inc_ref(v___y_4097_);
lean_inc(v___y_4096_);
lean_inc_ref(v___y_4095_);
lean_inc(v___y_4094_);
lean_inc_ref(v___y_4093_);
lean_inc(v___y_4092_);
lean_inc_ref(v___y_4091_);
lean_inc(v___y_4090_);
lean_inc(v___y_4089_);
lean_inc_ref(v___y_4088_);
v___x_4113_ = lean_apply_13(v___f_4086_, v___x_4109_, v___y_4088_, v___y_4089_, v___y_4090_, v___y_4091_, v___y_4092_, v___y_4093_, v___y_4094_, v___y_4095_, v___y_4096_, v___y_4097_, v___y_4098_, lean_box(0));
return v___x_4113_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1___boxed(lean_object* v___x_4116_, lean_object* v___f_4117_, lean_object* v_____r_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_, lean_object* v___y_4123_, lean_object* v___y_4124_, lean_object* v___y_4125_, lean_object* v___y_4126_, lean_object* v___y_4127_, lean_object* v___y_4128_, lean_object* v___y_4129_, lean_object* v___y_4130_){
_start:
{
uint8_t v___x_22254__boxed_4131_; lean_object* v_res_4132_; 
v___x_22254__boxed_4131_ = lean_unbox(v___x_4116_);
v_res_4132_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1(v___x_22254__boxed_4131_, v___f_4117_, v_____r_4118_, v___y_4119_, v___y_4120_, v___y_4121_, v___y_4122_, v___y_4123_, v___y_4124_, v___y_4125_, v___y_4126_, v___y_4127_, v___y_4128_, v___y_4129_);
lean_dec(v___y_4129_);
lean_dec_ref(v___y_4128_);
lean_dec(v___y_4127_);
lean_dec_ref(v___y_4126_);
lean_dec(v___y_4125_);
lean_dec_ref(v___y_4124_);
lean_dec(v___y_4123_);
lean_dec_ref(v___y_4122_);
lean_dec(v___y_4121_);
lean_dec(v___y_4120_);
lean_dec_ref(v___y_4119_);
return v_res_4132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__2(lean_object* v___x_4133_, lean_object* v_hypotheses_4134_, uint8_t v_cacheId_4135_, lean_object* v_methods_4136_, lean_object* v_config_4137_, lean_object* v___x_4138_, lean_object* v___x_4139_, lean_object* v___x_4140_, lean_object* v_toMonadRef_4141_, lean_object* v___f_4142_, lean_object* v_next_4143_, lean_object* v_acc_4144_, lean_object* v_h_4145_, lean_object* v_G_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_, lean_object* v___y_4149_, lean_object* v___y_4150_, lean_object* v___y_4151_, lean_object* v___y_4152_, lean_object* v___y_4153_, lean_object* v___y_4154_, lean_object* v___y_4155_, lean_object* v___y_4156_, lean_object* v___y_4157_){
_start:
{
lean_object* v___y_4160_; uint8_t v___x_4182_; 
v___x_4182_ = lean_nat_dec_lt(v_next_4143_, v___x_4133_);
if (v___x_4182_ == 0)
{
lean_object* v___x_4183_; 
lean_dec_ref(v_G_4146_);
lean_dec(v___f_4142_);
lean_dec_ref(v_toMonadRef_4141_);
lean_dec_ref(v___x_4140_);
lean_dec_ref(v___x_4139_);
lean_dec(v___x_4138_);
lean_dec_ref(v_config_4137_);
lean_dec_ref(v_methods_4136_);
v___x_4183_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4183_, 0, v_acc_4144_);
return v___x_4183_;
}
else
{
lean_object* v_snd_4184_; lean_object* v___x_4186_; uint8_t v_isShared_4187_; uint8_t v_isSharedCheck_4256_; 
v_snd_4184_ = lean_ctor_get(v_acc_4144_, 1);
v_isSharedCheck_4256_ = !lean_is_exclusive(v_acc_4144_);
if (v_isSharedCheck_4256_ == 0)
{
lean_object* v_unused_4257_; 
v_unused_4257_ = lean_ctor_get(v_acc_4144_, 0);
lean_dec(v_unused_4257_);
v___x_4186_ = v_acc_4144_;
v_isShared_4187_ = v_isSharedCheck_4256_;
goto v_resetjp_4185_;
}
else
{
lean_inc(v_snd_4184_);
lean_dec(v_acc_4144_);
v___x_4186_ = lean_box(0);
v_isShared_4187_ = v_isSharedCheck_4256_;
goto v_resetjp_4185_;
}
v_resetjp_4185_:
{
lean_object* v___x_4188_; lean_object* v___x_4189_; 
v___x_4188_ = lean_array_fget_borrowed(v_hypotheses_4134_, v_next_4143_);
lean_inc(v___x_4188_);
v___x_4189_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg(v_cacheId_4135_, v_methods_4136_, v_config_4137_, v___x_4188_, v___y_4148_, v___y_4152_, v___y_4153_, v___y_4154_, v___y_4155_, v___y_4156_, v___y_4157_);
if (lean_obj_tag(v___x_4189_) == 0)
{
lean_object* v_a_4190_; lean_object* v_type_4191_; lean_object* v_value_4192_; uint8_t v___x_4193_; 
v_a_4190_ = lean_ctor_get(v___x_4189_, 0);
lean_inc(v_a_4190_);
lean_dec_ref_known(v___x_4189_, 1);
v_type_4191_ = lean_ctor_get(v_a_4190_, 1);
v_value_4192_ = lean_ctor_get(v_a_4190_, 2);
v___x_4193_ = l_Lean_Expr_isFalse(v_type_4191_);
if (v___x_4193_ == 0)
{
lean_object* v_type_4194_; lean_object* v___f_4195_; uint8_t v___x_4196_; 
lean_del_object(v___x_4186_);
v_type_4194_ = lean_ctor_get(v___x_4188_, 1);
lean_inc(v___x_4138_);
lean_inc(v_a_4190_);
lean_inc(v_snd_4184_);
v___f_4195_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0___boxed), 16, 3);
lean_closure_set(v___f_4195_, 0, v_snd_4184_);
lean_closure_set(v___f_4195_, 1, v_a_4190_);
lean_closure_set(v___f_4195_, 2, v___x_4138_);
v___x_4196_ = lean_expr_eqv(v_type_4194_, v_type_4191_);
if (v___x_4196_ == 0)
{
lean_object* v_toCold_4197_; lean_object* v_options_4198_; lean_object* v_inheritedTraceOptions_4199_; uint8_t v_hasTrace_4200_; 
lean_inc_ref(v_type_4191_);
lean_dec(v_a_4190_);
lean_dec(v_snd_4184_);
lean_dec(v___x_4138_);
v_toCold_4197_ = lean_ctor_get(v___y_4156_, 0);
v_options_4198_ = lean_ctor_get(v_toCold_4197_, 2);
v_inheritedTraceOptions_4199_ = lean_ctor_get(v_toCold_4197_, 11);
v_hasTrace_4200_ = lean_ctor_get_uint8(v_options_4198_, sizeof(void*)*1);
if (v_hasTrace_4200_ == 0)
{
lean_dec_ref(v_type_4191_);
lean_dec(v___f_4142_);
lean_dec_ref(v_toMonadRef_4141_);
lean_dec_ref(v___x_4140_);
lean_dec_ref(v___x_4139_);
goto v___jp_4201_;
}
else
{
lean_object* v___x_4204_; lean_object* v___x_4205_; uint8_t v___x_4206_; 
v___x_4204_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_4205_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_4206_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4199_, v_options_4198_, v___x_4205_);
if (v___x_4206_ == 0)
{
lean_dec_ref(v_type_4191_);
lean_dec(v___f_4142_);
lean_dec_ref(v_toMonadRef_4141_);
lean_dec_ref(v___x_4140_);
lean_dec_ref(v___x_4139_);
goto v___jp_4201_;
}
else
{
lean_object* v___x_4207_; lean_object* v___x_4208_; lean_object* v___x_4209_; lean_object* v___x_4210_; lean_object* v___x_4211_; lean_object* v___x_22180__overap_4212_; lean_object* v___x_4213_; 
lean_inc_ref(v_type_4194_);
v___x_4207_ = l_Lean_MessageData_ofExpr(v_type_4194_);
v___x_4208_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1);
v___x_4209_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4209_, 0, v___x_4207_);
lean_ctor_set(v___x_4209_, 1, v___x_4208_);
v___x_4210_ = l_Lean_MessageData_ofExpr(v_type_4191_);
v___x_4211_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4211_, 0, v___x_4209_);
lean_ctor_set(v___x_4211_, 1, v___x_4210_);
v___x_22180__overap_4212_ = l_Lean_addTrace___redArg(v___x_4139_, v___x_4140_, v_toMonadRef_4141_, v___f_4142_, v___x_4204_, v___x_4211_);
lean_inc(v___y_4157_);
lean_inc_ref(v___y_4156_);
lean_inc(v___y_4155_);
lean_inc_ref(v___y_4154_);
lean_inc(v___y_4153_);
lean_inc_ref(v___y_4152_);
lean_inc(v___y_4151_);
lean_inc_ref(v___y_4150_);
lean_inc(v___y_4149_);
lean_inc(v___y_4148_);
lean_inc_ref(v___y_4147_);
v___x_4213_ = lean_apply_12(v___x_22180__overap_4212_, v___y_4147_, v___y_4148_, v___y_4149_, v___y_4150_, v___y_4151_, v___y_4152_, v___y_4153_, v___y_4154_, v___y_4155_, v___y_4156_, v___y_4157_, lean_box(0));
if (lean_obj_tag(v___x_4213_) == 0)
{
lean_object* v_a_4214_; lean_object* v___x_4215_; 
v_a_4214_ = lean_ctor_get(v___x_4213_, 0);
lean_inc(v_a_4214_);
lean_dec_ref_known(v___x_4213_, 1);
v___x_4215_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1(v___x_4182_, v___f_4195_, v_a_4214_, v___y_4147_, v___y_4148_, v___y_4149_, v___y_4150_, v___y_4151_, v___y_4152_, v___y_4153_, v___y_4154_, v___y_4155_, v___y_4156_, v___y_4157_);
v___y_4160_ = v___x_4215_;
goto v___jp_4159_;
}
else
{
lean_object* v_a_4216_; lean_object* v___x_4218_; uint8_t v_isShared_4219_; uint8_t v_isSharedCheck_4223_; 
lean_dec_ref(v___f_4195_);
lean_dec_ref(v_G_4146_);
v_a_4216_ = lean_ctor_get(v___x_4213_, 0);
v_isSharedCheck_4223_ = !lean_is_exclusive(v___x_4213_);
if (v_isSharedCheck_4223_ == 0)
{
v___x_4218_ = v___x_4213_;
v_isShared_4219_ = v_isSharedCheck_4223_;
goto v_resetjp_4217_;
}
else
{
lean_inc(v_a_4216_);
lean_dec(v___x_4213_);
v___x_4218_ = lean_box(0);
v_isShared_4219_ = v_isSharedCheck_4223_;
goto v_resetjp_4217_;
}
v_resetjp_4217_:
{
lean_object* v___x_4221_; 
if (v_isShared_4219_ == 0)
{
v___x_4221_ = v___x_4218_;
goto v_reusejp_4220_;
}
else
{
lean_object* v_reuseFailAlloc_4222_; 
v_reuseFailAlloc_4222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4222_, 0, v_a_4216_);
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
v___jp_4201_:
{
lean_object* v___x_4202_; lean_object* v___x_4203_; 
v___x_4202_ = lean_box(0);
v___x_4203_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1(v___x_4182_, v___f_4195_, v___x_4202_, v___y_4147_, v___y_4148_, v___y_4149_, v___y_4150_, v___y_4151_, v___y_4152_, v___y_4153_, v___y_4154_, v___y_4155_, v___y_4156_, v___y_4157_);
v___y_4160_ = v___x_4203_;
goto v___jp_4159_;
}
}
else
{
lean_object* v___x_4224_; lean_object* v___x_4225_; 
lean_dec_ref(v___f_4195_);
lean_dec(v___f_4142_);
lean_dec_ref(v_toMonadRef_4141_);
lean_dec_ref(v___x_4140_);
lean_dec_ref(v___x_4139_);
v___x_4224_ = lean_box(0);
v___x_4225_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0(v_snd_4184_, v_a_4190_, v___x_4138_, v___x_4224_, v___y_4147_, v___y_4148_, v___y_4149_, v___y_4150_, v___y_4151_, v___y_4152_, v___y_4153_, v___y_4154_, v___y_4155_, v___y_4156_, v___y_4157_);
v___y_4160_ = v___x_4225_;
goto v___jp_4159_;
}
}
else
{
lean_object* v___x_4226_; 
lean_inc_ref(v_value_4192_);
lean_dec(v_a_4190_);
lean_dec_ref(v_G_4146_);
lean_dec(v___f_4142_);
lean_dec_ref(v_toMonadRef_4141_);
lean_dec_ref(v___x_4140_);
lean_dec_ref(v___x_4139_);
lean_dec(v___x_4138_);
v___x_4226_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(v_value_4192_, v___y_4148_, v___y_4149_, v___y_4150_, v___y_4151_, v___y_4152_, v___y_4153_, v___y_4154_, v___y_4155_, v___y_4156_, v___y_4157_);
if (lean_obj_tag(v___x_4226_) == 0)
{
lean_object* v___x_4228_; uint8_t v_isShared_4229_; uint8_t v_isSharedCheck_4238_; 
v_isSharedCheck_4238_ = !lean_is_exclusive(v___x_4226_);
if (v_isSharedCheck_4238_ == 0)
{
lean_object* v_unused_4239_; 
v_unused_4239_ = lean_ctor_get(v___x_4226_, 0);
lean_dec(v_unused_4239_);
v___x_4228_ = v___x_4226_;
v_isShared_4229_ = v_isSharedCheck_4238_;
goto v_resetjp_4227_;
}
else
{
lean_dec(v___x_4226_);
v___x_4228_ = lean_box(0);
v_isShared_4229_ = v_isSharedCheck_4238_;
goto v_resetjp_4227_;
}
v_resetjp_4227_:
{
lean_object* v___x_4230_; lean_object* v___x_4231_; lean_object* v___x_4233_; 
v___x_4230_ = lean_box(v___x_4182_);
v___x_4231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4231_, 0, v___x_4230_);
if (v_isShared_4187_ == 0)
{
lean_ctor_set(v___x_4186_, 0, v___x_4231_);
v___x_4233_ = v___x_4186_;
goto v_reusejp_4232_;
}
else
{
lean_object* v_reuseFailAlloc_4237_; 
v_reuseFailAlloc_4237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4237_, 0, v___x_4231_);
lean_ctor_set(v_reuseFailAlloc_4237_, 1, v_snd_4184_);
v___x_4233_ = v_reuseFailAlloc_4237_;
goto v_reusejp_4232_;
}
v_reusejp_4232_:
{
lean_object* v___x_4235_; 
if (v_isShared_4229_ == 0)
{
lean_ctor_set(v___x_4228_, 0, v___x_4233_);
v___x_4235_ = v___x_4228_;
goto v_reusejp_4234_;
}
else
{
lean_object* v_reuseFailAlloc_4236_; 
v_reuseFailAlloc_4236_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4236_, 0, v___x_4233_);
v___x_4235_ = v_reuseFailAlloc_4236_;
goto v_reusejp_4234_;
}
v_reusejp_4234_:
{
return v___x_4235_;
}
}
}
}
else
{
lean_object* v_a_4240_; lean_object* v___x_4242_; uint8_t v_isShared_4243_; uint8_t v_isSharedCheck_4247_; 
lean_del_object(v___x_4186_);
lean_dec(v_snd_4184_);
v_a_4240_ = lean_ctor_get(v___x_4226_, 0);
v_isSharedCheck_4247_ = !lean_is_exclusive(v___x_4226_);
if (v_isSharedCheck_4247_ == 0)
{
v___x_4242_ = v___x_4226_;
v_isShared_4243_ = v_isSharedCheck_4247_;
goto v_resetjp_4241_;
}
else
{
lean_inc(v_a_4240_);
lean_dec(v___x_4226_);
v___x_4242_ = lean_box(0);
v_isShared_4243_ = v_isSharedCheck_4247_;
goto v_resetjp_4241_;
}
v_resetjp_4241_:
{
lean_object* v___x_4245_; 
if (v_isShared_4243_ == 0)
{
v___x_4245_ = v___x_4242_;
goto v_reusejp_4244_;
}
else
{
lean_object* v_reuseFailAlloc_4246_; 
v_reuseFailAlloc_4246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4246_, 0, v_a_4240_);
v___x_4245_ = v_reuseFailAlloc_4246_;
goto v_reusejp_4244_;
}
v_reusejp_4244_:
{
return v___x_4245_;
}
}
}
}
}
else
{
lean_object* v_a_4248_; lean_object* v___x_4250_; uint8_t v_isShared_4251_; uint8_t v_isSharedCheck_4255_; 
lean_del_object(v___x_4186_);
lean_dec(v_snd_4184_);
lean_dec_ref(v_G_4146_);
lean_dec(v___f_4142_);
lean_dec_ref(v_toMonadRef_4141_);
lean_dec_ref(v___x_4140_);
lean_dec_ref(v___x_4139_);
lean_dec(v___x_4138_);
v_a_4248_ = lean_ctor_get(v___x_4189_, 0);
v_isSharedCheck_4255_ = !lean_is_exclusive(v___x_4189_);
if (v_isSharedCheck_4255_ == 0)
{
v___x_4250_ = v___x_4189_;
v_isShared_4251_ = v_isSharedCheck_4255_;
goto v_resetjp_4249_;
}
else
{
lean_inc(v_a_4248_);
lean_dec(v___x_4189_);
v___x_4250_ = lean_box(0);
v_isShared_4251_ = v_isSharedCheck_4255_;
goto v_resetjp_4249_;
}
v_resetjp_4249_:
{
lean_object* v___x_4253_; 
if (v_isShared_4251_ == 0)
{
v___x_4253_ = v___x_4250_;
goto v_reusejp_4252_;
}
else
{
lean_object* v_reuseFailAlloc_4254_; 
v_reuseFailAlloc_4254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4254_, 0, v_a_4248_);
v___x_4253_ = v_reuseFailAlloc_4254_;
goto v_reusejp_4252_;
}
v_reusejp_4252_:
{
return v___x_4253_;
}
}
}
}
}
v___jp_4159_:
{
if (lean_obj_tag(v___y_4160_) == 0)
{
lean_object* v_a_4161_; lean_object* v___x_4163_; uint8_t v_isShared_4164_; uint8_t v_isSharedCheck_4173_; 
v_a_4161_ = lean_ctor_get(v___y_4160_, 0);
v_isSharedCheck_4173_ = !lean_is_exclusive(v___y_4160_);
if (v_isSharedCheck_4173_ == 0)
{
v___x_4163_ = v___y_4160_;
v_isShared_4164_ = v_isSharedCheck_4173_;
goto v_resetjp_4162_;
}
else
{
lean_inc(v_a_4161_);
lean_dec(v___y_4160_);
v___x_4163_ = lean_box(0);
v_isShared_4164_ = v_isSharedCheck_4173_;
goto v_resetjp_4162_;
}
v_resetjp_4162_:
{
if (lean_obj_tag(v_a_4161_) == 0)
{
lean_object* v_a_4165_; lean_object* v___x_4167_; 
lean_dec_ref(v_G_4146_);
v_a_4165_ = lean_ctor_get(v_a_4161_, 0);
lean_inc(v_a_4165_);
lean_dec_ref_known(v_a_4161_, 1);
if (v_isShared_4164_ == 0)
{
lean_ctor_set(v___x_4163_, 0, v_a_4165_);
v___x_4167_ = v___x_4163_;
goto v_reusejp_4166_;
}
else
{
lean_object* v_reuseFailAlloc_4168_; 
v_reuseFailAlloc_4168_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4168_, 0, v_a_4165_);
v___x_4167_ = v_reuseFailAlloc_4168_;
goto v_reusejp_4166_;
}
v_reusejp_4166_:
{
return v___x_4167_;
}
}
else
{
lean_object* v_a_4169_; lean_object* v___x_4170_; lean_object* v___x_4171_; lean_object* v___x_4172_; 
lean_del_object(v___x_4163_);
v_a_4169_ = lean_ctor_get(v_a_4161_, 0);
lean_inc(v_a_4169_);
lean_dec_ref_known(v_a_4161_, 1);
v___x_4170_ = lean_unsigned_to_nat(1u);
v___x_4171_ = lean_nat_add(v_next_4143_, v___x_4170_);
lean_inc(v___y_4157_);
lean_inc_ref(v___y_4156_);
lean_inc(v___y_4155_);
lean_inc_ref(v___y_4154_);
lean_inc(v___y_4153_);
lean_inc_ref(v___y_4152_);
lean_inc(v___y_4151_);
lean_inc_ref(v___y_4150_);
lean_inc(v___y_4149_);
lean_inc(v___y_4148_);
lean_inc_ref(v___y_4147_);
v___x_4172_ = lean_apply_16(v_G_4146_, v___x_4171_, v_a_4169_, lean_box(0), lean_box(0), v___y_4147_, v___y_4148_, v___y_4149_, v___y_4150_, v___y_4151_, v___y_4152_, v___y_4153_, v___y_4154_, v___y_4155_, v___y_4156_, v___y_4157_, lean_box(0));
return v___x_4172_;
}
}
}
else
{
lean_object* v_a_4174_; lean_object* v___x_4176_; uint8_t v_isShared_4177_; uint8_t v_isSharedCheck_4181_; 
lean_dec_ref(v_G_4146_);
v_a_4174_ = lean_ctor_get(v___y_4160_, 0);
v_isSharedCheck_4181_ = !lean_is_exclusive(v___y_4160_);
if (v_isSharedCheck_4181_ == 0)
{
v___x_4176_ = v___y_4160_;
v_isShared_4177_ = v_isSharedCheck_4181_;
goto v_resetjp_4175_;
}
else
{
lean_inc(v_a_4174_);
lean_dec(v___y_4160_);
v___x_4176_ = lean_box(0);
v_isShared_4177_ = v_isSharedCheck_4181_;
goto v_resetjp_4175_;
}
v_resetjp_4175_:
{
lean_object* v___x_4179_; 
if (v_isShared_4177_ == 0)
{
v___x_4179_ = v___x_4176_;
goto v_reusejp_4178_;
}
else
{
lean_object* v_reuseFailAlloc_4180_; 
v_reuseFailAlloc_4180_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4180_, 0, v_a_4174_);
v___x_4179_ = v_reuseFailAlloc_4180_;
goto v_reusejp_4178_;
}
v_reusejp_4178_:
{
return v___x_4179_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__2___boxed(lean_object** _args){
lean_object* v___x_4258_ = _args[0];
lean_object* v_hypotheses_4259_ = _args[1];
lean_object* v_cacheId_4260_ = _args[2];
lean_object* v_methods_4261_ = _args[3];
lean_object* v_config_4262_ = _args[4];
lean_object* v___x_4263_ = _args[5];
lean_object* v___x_4264_ = _args[6];
lean_object* v___x_4265_ = _args[7];
lean_object* v_toMonadRef_4266_ = _args[8];
lean_object* v___f_4267_ = _args[9];
lean_object* v_next_4268_ = _args[10];
lean_object* v_acc_4269_ = _args[11];
lean_object* v_h_4270_ = _args[12];
lean_object* v_G_4271_ = _args[13];
lean_object* v___y_4272_ = _args[14];
lean_object* v___y_4273_ = _args[15];
lean_object* v___y_4274_ = _args[16];
lean_object* v___y_4275_ = _args[17];
lean_object* v___y_4276_ = _args[18];
lean_object* v___y_4277_ = _args[19];
lean_object* v___y_4278_ = _args[20];
lean_object* v___y_4279_ = _args[21];
lean_object* v___y_4280_ = _args[22];
lean_object* v___y_4281_ = _args[23];
lean_object* v___y_4282_ = _args[24];
lean_object* v___y_4283_ = _args[25];
_start:
{
uint8_t v_cacheId_boxed_4284_; lean_object* v_res_4285_; 
v_cacheId_boxed_4284_ = lean_unbox(v_cacheId_4260_);
v_res_4285_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__2(v___x_4258_, v_hypotheses_4259_, v_cacheId_boxed_4284_, v_methods_4261_, v_config_4262_, v___x_4263_, v___x_4264_, v___x_4265_, v_toMonadRef_4266_, v___f_4267_, v_next_4268_, v_acc_4269_, v_h_4270_, v_G_4271_, v___y_4272_, v___y_4273_, v___y_4274_, v___y_4275_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_, v___y_4280_, v___y_4281_, v___y_4282_);
lean_dec(v___y_4282_);
lean_dec_ref(v___y_4281_);
lean_dec(v___y_4280_);
lean_dec_ref(v___y_4279_);
lean_dec(v___y_4278_);
lean_dec_ref(v___y_4277_);
lean_dec(v___y_4276_);
lean_dec_ref(v___y_4275_);
lean_dec(v___y_4274_);
lean_dec(v___y_4273_);
lean_dec_ref(v___y_4272_);
lean_dec(v_next_4268_);
lean_dec_ref(v_hypotheses_4259_);
lean_dec(v___x_4258_);
return v_res_4285_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps(uint8_t v_cacheId_4286_, lean_object* v_methods_4287_, lean_object* v_config_4288_, lean_object* v_a_4289_, lean_object* v_a_4290_, lean_object* v_a_4291_, lean_object* v_a_4292_, lean_object* v_a_4293_, lean_object* v_a_4294_, lean_object* v_a_4295_, lean_object* v_a_4296_, lean_object* v_a_4297_, lean_object* v_a_4298_, lean_object* v_a_4299_){
_start:
{
lean_object* v___x_4301_; lean_object* v_toApplicative_4302_; lean_object* v_toFunctor_4303_; lean_object* v_toSeq_4304_; lean_object* v_toSeqLeft_4305_; lean_object* v_toSeqRight_4306_; lean_object* v___f_4307_; lean_object* v___f_4308_; lean_object* v___f_4309_; lean_object* v___f_4310_; lean_object* v___x_4311_; lean_object* v___f_4312_; lean_object* v___f_4313_; lean_object* v___f_4314_; lean_object* v___x_4315_; lean_object* v___x_4316_; lean_object* v___x_4317_; lean_object* v_toApplicative_4318_; lean_object* v___x_4320_; uint8_t v_isShared_4321_; uint8_t v_isSharedCheck_4406_; 
v___x_4301_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3);
v_toApplicative_4302_ = lean_ctor_get(v___x_4301_, 0);
v_toFunctor_4303_ = lean_ctor_get(v_toApplicative_4302_, 0);
v_toSeq_4304_ = lean_ctor_get(v_toApplicative_4302_, 2);
v_toSeqLeft_4305_ = lean_ctor_get(v_toApplicative_4302_, 3);
v_toSeqRight_4306_ = lean_ctor_get(v_toApplicative_4302_, 4);
v___f_4307_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__4));
v___f_4308_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__5));
lean_inc_ref_n(v_toFunctor_4303_, 2);
v___f_4309_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_4309_, 0, v_toFunctor_4303_);
v___f_4310_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4310_, 0, v_toFunctor_4303_);
v___x_4311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4311_, 0, v___f_4309_);
lean_ctor_set(v___x_4311_, 1, v___f_4310_);
lean_inc(v_toSeqRight_4306_);
v___f_4312_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4312_, 0, v_toSeqRight_4306_);
lean_inc(v_toSeqLeft_4305_);
v___f_4313_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_4313_, 0, v_toSeqLeft_4305_);
lean_inc(v_toSeq_4304_);
v___f_4314_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4314_, 0, v_toSeq_4304_);
v___x_4315_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4315_, 0, v___x_4311_);
lean_ctor_set(v___x_4315_, 1, v___f_4307_);
lean_ctor_set(v___x_4315_, 2, v___f_4314_);
lean_ctor_set(v___x_4315_, 3, v___f_4313_);
lean_ctor_set(v___x_4315_, 4, v___f_4312_);
v___x_4316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4316_, 0, v___x_4315_);
lean_ctor_set(v___x_4316_, 1, v___f_4308_);
v___x_4317_ = l_StateRefT_x27_instMonad___redArg(v___x_4316_);
v_toApplicative_4318_ = lean_ctor_get(v___x_4317_, 0);
v_isSharedCheck_4406_ = !lean_is_exclusive(v___x_4317_);
if (v_isSharedCheck_4406_ == 0)
{
lean_object* v_unused_4407_; 
v_unused_4407_ = lean_ctor_get(v___x_4317_, 1);
lean_dec(v_unused_4407_);
v___x_4320_ = v___x_4317_;
v_isShared_4321_ = v_isSharedCheck_4406_;
goto v_resetjp_4319_;
}
else
{
lean_inc(v_toApplicative_4318_);
lean_dec(v___x_4317_);
v___x_4320_ = lean_box(0);
v_isShared_4321_ = v_isSharedCheck_4406_;
goto v_resetjp_4319_;
}
v_resetjp_4319_:
{
lean_object* v_toFunctor_4322_; lean_object* v_toSeq_4323_; lean_object* v_toSeqLeft_4324_; lean_object* v_toSeqRight_4325_; lean_object* v___x_4327_; uint8_t v_isShared_4328_; uint8_t v_isSharedCheck_4404_; 
v_toFunctor_4322_ = lean_ctor_get(v_toApplicative_4318_, 0);
v_toSeq_4323_ = lean_ctor_get(v_toApplicative_4318_, 2);
v_toSeqLeft_4324_ = lean_ctor_get(v_toApplicative_4318_, 3);
v_toSeqRight_4325_ = lean_ctor_get(v_toApplicative_4318_, 4);
v_isSharedCheck_4404_ = !lean_is_exclusive(v_toApplicative_4318_);
if (v_isSharedCheck_4404_ == 0)
{
lean_object* v_unused_4405_; 
v_unused_4405_ = lean_ctor_get(v_toApplicative_4318_, 1);
lean_dec(v_unused_4405_);
v___x_4327_ = v_toApplicative_4318_;
v_isShared_4328_ = v_isSharedCheck_4404_;
goto v_resetjp_4326_;
}
else
{
lean_inc(v_toSeqRight_4325_);
lean_inc(v_toSeqLeft_4324_);
lean_inc(v_toSeq_4323_);
lean_inc(v_toFunctor_4322_);
lean_dec(v_toApplicative_4318_);
v___x_4327_ = lean_box(0);
v_isShared_4328_ = v_isSharedCheck_4404_;
goto v_resetjp_4326_;
}
v_resetjp_4326_:
{
lean_object* v___f_4329_; lean_object* v___f_4330_; lean_object* v___f_4331_; lean_object* v___f_4332_; lean_object* v___x_4333_; lean_object* v___f_4334_; lean_object* v___f_4335_; lean_object* v___f_4336_; lean_object* v___x_4338_; 
v___f_4329_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__6));
v___f_4330_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__7));
lean_inc_ref(v_toFunctor_4322_);
v___f_4331_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_4331_, 0, v_toFunctor_4322_);
v___f_4332_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4332_, 0, v_toFunctor_4322_);
v___x_4333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4333_, 0, v___f_4331_);
lean_ctor_set(v___x_4333_, 1, v___f_4332_);
v___f_4334_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4334_, 0, v_toSeqRight_4325_);
v___f_4335_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_4335_, 0, v_toSeqLeft_4324_);
v___f_4336_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4336_, 0, v_toSeq_4323_);
if (v_isShared_4328_ == 0)
{
lean_ctor_set(v___x_4327_, 4, v___f_4334_);
lean_ctor_set(v___x_4327_, 3, v___f_4335_);
lean_ctor_set(v___x_4327_, 2, v___f_4336_);
lean_ctor_set(v___x_4327_, 1, v___f_4329_);
lean_ctor_set(v___x_4327_, 0, v___x_4333_);
v___x_4338_ = v___x_4327_;
goto v_reusejp_4337_;
}
else
{
lean_object* v_reuseFailAlloc_4403_; 
v_reuseFailAlloc_4403_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4403_, 0, v___x_4333_);
lean_ctor_set(v_reuseFailAlloc_4403_, 1, v___f_4329_);
lean_ctor_set(v_reuseFailAlloc_4403_, 2, v___f_4336_);
lean_ctor_set(v_reuseFailAlloc_4403_, 3, v___f_4335_);
lean_ctor_set(v_reuseFailAlloc_4403_, 4, v___f_4334_);
v___x_4338_ = v_reuseFailAlloc_4403_;
goto v_reusejp_4337_;
}
v_reusejp_4337_:
{
lean_object* v___x_4340_; 
if (v_isShared_4321_ == 0)
{
lean_ctor_set(v___x_4320_, 1, v___f_4330_);
lean_ctor_set(v___x_4320_, 0, v___x_4338_);
v___x_4340_ = v___x_4320_;
goto v_reusejp_4339_;
}
else
{
lean_object* v_reuseFailAlloc_4402_; 
v_reuseFailAlloc_4402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4402_, 0, v___x_4338_);
lean_ctor_set(v_reuseFailAlloc_4402_, 1, v___f_4330_);
v___x_4340_ = v_reuseFailAlloc_4402_;
goto v_reusejp_4339_;
}
v_reusejp_4339_:
{
lean_object* v___x_4341_; lean_object* v___x_4342_; lean_object* v___x_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; lean_object* v___x_4346_; lean_object* v___x_4347_; lean_object* v___x_4348_; lean_object* v_toMonadRef_4349_; lean_object* v___f_4350_; lean_object* v___x_4351_; lean_object* v___x_4352_; lean_object* v_hypotheses_4353_; lean_object* v___x_4354_; lean_object* v_newHyps_4355_; lean_object* v___x_4356_; lean_object* v___x_4357_; lean_object* v___x_4358_; lean_object* v___f_4359_; lean_object* v___x_4360_; lean_object* v___x_22078__overap_4361_; lean_object* v___x_4362_; 
v___x_4341_ = l_StateRefT_x27_instMonad___redArg(v___x_4340_);
v___x_4342_ = l_ReaderT_instMonad___redArg(v___x_4341_);
v___x_4343_ = l_StateRefT_x27_instMonad___redArg(v___x_4342_);
v___x_4344_ = l_ReaderT_instMonad___redArg(v___x_4343_);
v___x_4345_ = l_ReaderT_instMonad___redArg(v___x_4344_);
v___x_4346_ = l_StateRefT_x27_instMonad___redArg(v___x_4345_);
v___x_4347_ = l_ReaderT_instMonad___redArg(v___x_4346_);
v___x_4348_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21);
v_toMonadRef_4349_ = lean_ctor_get(v___x_4348_, 0);
v___f_4350_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35);
v___x_4351_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10);
v___x_4352_ = lean_st_ref_get(v_a_4290_);
v_hypotheses_4353_ = lean_ctor_get(v___x_4352_, 3);
lean_inc_ref(v_hypotheses_4353_);
lean_dec(v___x_4352_);
v___x_4354_ = lean_array_get_size(v_hypotheses_4353_);
v_newHyps_4355_ = lean_mk_empty_array_with_capacity(v___x_4354_);
v___x_4356_ = lean_unsigned_to_nat(0u);
v___x_4357_ = lean_box(0);
v___x_4358_ = lean_box(v_cacheId_4286_);
lean_inc_ref(v_toMonadRef_4349_);
v___f_4359_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__2___boxed), 26, 10);
lean_closure_set(v___f_4359_, 0, v___x_4354_);
lean_closure_set(v___f_4359_, 1, v_hypotheses_4353_);
lean_closure_set(v___f_4359_, 2, v___x_4358_);
lean_closure_set(v___f_4359_, 3, v_methods_4287_);
lean_closure_set(v___f_4359_, 4, v_config_4288_);
lean_closure_set(v___f_4359_, 5, v___x_4357_);
lean_closure_set(v___f_4359_, 6, v___x_4347_);
lean_closure_set(v___f_4359_, 7, v___x_4351_);
lean_closure_set(v___f_4359_, 8, v_toMonadRef_4349_);
lean_closure_set(v___f_4359_, 9, v___f_4350_);
v___x_4360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4360_, 0, v___x_4357_);
lean_ctor_set(v___x_4360_, 1, v_newHyps_4355_);
v___x_22078__overap_4361_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_4359_, v___x_4356_, v___x_4360_, lean_box(0));
lean_inc(v_a_4299_);
lean_inc_ref(v_a_4298_);
lean_inc(v_a_4297_);
lean_inc_ref(v_a_4296_);
lean_inc(v_a_4295_);
lean_inc_ref(v_a_4294_);
lean_inc(v_a_4293_);
lean_inc_ref(v_a_4292_);
lean_inc(v_a_4291_);
lean_inc(v_a_4290_);
lean_inc_ref(v_a_4289_);
v___x_4362_ = lean_apply_12(v___x_22078__overap_4361_, v_a_4289_, v_a_4290_, v_a_4291_, v_a_4292_, v_a_4293_, v_a_4294_, v_a_4295_, v_a_4296_, v_a_4297_, v_a_4298_, v_a_4299_, lean_box(0));
if (lean_obj_tag(v___x_4362_) == 0)
{
lean_object* v_a_4363_; lean_object* v___x_4365_; uint8_t v_isShared_4366_; uint8_t v_isSharedCheck_4393_; 
v_a_4363_ = lean_ctor_get(v___x_4362_, 0);
v_isSharedCheck_4393_ = !lean_is_exclusive(v___x_4362_);
if (v_isSharedCheck_4393_ == 0)
{
v___x_4365_ = v___x_4362_;
v_isShared_4366_ = v_isSharedCheck_4393_;
goto v_resetjp_4364_;
}
else
{
lean_inc(v_a_4363_);
lean_dec(v___x_4362_);
v___x_4365_ = lean_box(0);
v_isShared_4366_ = v_isSharedCheck_4393_;
goto v_resetjp_4364_;
}
v_resetjp_4364_:
{
lean_object* v_fst_4367_; 
v_fst_4367_ = lean_ctor_get(v_a_4363_, 0);
if (lean_obj_tag(v_fst_4367_) == 0)
{
lean_object* v_snd_4368_; lean_object* v___x_4369_; lean_object* v_caches_4370_; lean_object* v_typeAnalysis_4371_; lean_object* v_target_4372_; uint8_t v_didChange_4373_; lean_object* v_eprBvProblem_4374_; lean_object* v___x_4376_; uint8_t v_isShared_4377_; uint8_t v_isSharedCheck_4387_; 
v_snd_4368_ = lean_ctor_get(v_a_4363_, 1);
lean_inc(v_snd_4368_);
lean_dec(v_a_4363_);
v___x_4369_ = lean_st_ref_take(v_a_4290_);
v_caches_4370_ = lean_ctor_get(v___x_4369_, 0);
v_typeAnalysis_4371_ = lean_ctor_get(v___x_4369_, 1);
v_target_4372_ = lean_ctor_get(v___x_4369_, 2);
v_didChange_4373_ = lean_ctor_get_uint8(v___x_4369_, sizeof(void*)*5);
v_eprBvProblem_4374_ = lean_ctor_get(v___x_4369_, 4);
v_isSharedCheck_4387_ = !lean_is_exclusive(v___x_4369_);
if (v_isSharedCheck_4387_ == 0)
{
lean_object* v_unused_4388_; 
v_unused_4388_ = lean_ctor_get(v___x_4369_, 3);
lean_dec(v_unused_4388_);
v___x_4376_ = v___x_4369_;
v_isShared_4377_ = v_isSharedCheck_4387_;
goto v_resetjp_4375_;
}
else
{
lean_inc(v_eprBvProblem_4374_);
lean_inc(v_target_4372_);
lean_inc(v_typeAnalysis_4371_);
lean_inc(v_caches_4370_);
lean_dec(v___x_4369_);
v___x_4376_ = lean_box(0);
v_isShared_4377_ = v_isSharedCheck_4387_;
goto v_resetjp_4375_;
}
v_resetjp_4375_:
{
lean_object* v___x_4379_; 
if (v_isShared_4377_ == 0)
{
lean_ctor_set(v___x_4376_, 3, v_snd_4368_);
v___x_4379_ = v___x_4376_;
goto v_reusejp_4378_;
}
else
{
lean_object* v_reuseFailAlloc_4386_; 
v_reuseFailAlloc_4386_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4386_, 0, v_caches_4370_);
lean_ctor_set(v_reuseFailAlloc_4386_, 1, v_typeAnalysis_4371_);
lean_ctor_set(v_reuseFailAlloc_4386_, 2, v_target_4372_);
lean_ctor_set(v_reuseFailAlloc_4386_, 3, v_snd_4368_);
lean_ctor_set(v_reuseFailAlloc_4386_, 4, v_eprBvProblem_4374_);
lean_ctor_set_uint8(v_reuseFailAlloc_4386_, sizeof(void*)*5, v_didChange_4373_);
v___x_4379_ = v_reuseFailAlloc_4386_;
goto v_reusejp_4378_;
}
v_reusejp_4378_:
{
lean_object* v___x_4380_; uint8_t v___x_4381_; lean_object* v___x_4382_; lean_object* v___x_4384_; 
v___x_4380_ = lean_st_ref_put(v_a_4290_, v___x_4379_);
v___x_4381_ = 0;
v___x_4382_ = lean_box(v___x_4381_);
if (v_isShared_4366_ == 0)
{
lean_ctor_set(v___x_4365_, 0, v___x_4382_);
v___x_4384_ = v___x_4365_;
goto v_reusejp_4383_;
}
else
{
lean_object* v_reuseFailAlloc_4385_; 
v_reuseFailAlloc_4385_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4385_, 0, v___x_4382_);
v___x_4384_ = v_reuseFailAlloc_4385_;
goto v_reusejp_4383_;
}
v_reusejp_4383_:
{
return v___x_4384_;
}
}
}
}
else
{
lean_object* v_val_4389_; lean_object* v___x_4391_; 
lean_inc_ref(v_fst_4367_);
lean_dec(v_a_4363_);
v_val_4389_ = lean_ctor_get(v_fst_4367_, 0);
lean_inc(v_val_4389_);
lean_dec_ref_known(v_fst_4367_, 1);
if (v_isShared_4366_ == 0)
{
lean_ctor_set(v___x_4365_, 0, v_val_4389_);
v___x_4391_ = v___x_4365_;
goto v_reusejp_4390_;
}
else
{
lean_object* v_reuseFailAlloc_4392_; 
v_reuseFailAlloc_4392_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4392_, 0, v_val_4389_);
v___x_4391_ = v_reuseFailAlloc_4392_;
goto v_reusejp_4390_;
}
v_reusejp_4390_:
{
return v___x_4391_;
}
}
}
}
else
{
lean_object* v_a_4394_; lean_object* v___x_4396_; uint8_t v_isShared_4397_; uint8_t v_isSharedCheck_4401_; 
v_a_4394_ = lean_ctor_get(v___x_4362_, 0);
v_isSharedCheck_4401_ = !lean_is_exclusive(v___x_4362_);
if (v_isSharedCheck_4401_ == 0)
{
v___x_4396_ = v___x_4362_;
v_isShared_4397_ = v_isSharedCheck_4401_;
goto v_resetjp_4395_;
}
else
{
lean_inc(v_a_4394_);
lean_dec(v___x_4362_);
v___x_4396_ = lean_box(0);
v_isShared_4397_ = v_isSharedCheck_4401_;
goto v_resetjp_4395_;
}
v_resetjp_4395_:
{
lean_object* v___x_4399_; 
if (v_isShared_4397_ == 0)
{
v___x_4399_ = v___x_4396_;
goto v_reusejp_4398_;
}
else
{
lean_object* v_reuseFailAlloc_4400_; 
v_reuseFailAlloc_4400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4400_, 0, v_a_4394_);
v___x_4399_ = v_reuseFailAlloc_4400_;
goto v_reusejp_4398_;
}
v_reusejp_4398_:
{
return v___x_4399_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___boxed(lean_object* v_cacheId_4408_, lean_object* v_methods_4409_, lean_object* v_config_4410_, lean_object* v_a_4411_, lean_object* v_a_4412_, lean_object* v_a_4413_, lean_object* v_a_4414_, lean_object* v_a_4415_, lean_object* v_a_4416_, lean_object* v_a_4417_, lean_object* v_a_4418_, lean_object* v_a_4419_, lean_object* v_a_4420_, lean_object* v_a_4421_, lean_object* v_a_4422_){
_start:
{
uint8_t v_cacheId_boxed_4423_; lean_object* v_res_4424_; 
v_cacheId_boxed_4423_ = lean_unbox(v_cacheId_4408_);
v_res_4424_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps(v_cacheId_boxed_4423_, v_methods_4409_, v_config_4410_, v_a_4411_, v_a_4412_, v_a_4413_, v_a_4414_, v_a_4415_, v_a_4416_, v_a_4417_, v_a_4418_, v_a_4419_, v_a_4420_, v_a_4421_);
lean_dec(v_a_4421_);
lean_dec_ref(v_a_4420_);
lean_dec(v_a_4419_);
lean_dec_ref(v_a_4418_);
lean_dec(v_a_4417_);
lean_dec_ref(v_a_4416_);
lean_dec(v_a_4415_);
lean_dec_ref(v_a_4414_);
lean_dec(v_a_4413_);
lean_dec(v_a_4412_);
lean_dec_ref(v_a_4411_);
return v_res_4424_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps___lam__2(lean_object* v___x_4425_, lean_object* v_hypotheses_4426_, uint8_t v_cacheId_4427_, lean_object* v_methods_4428_, lean_object* v_config_4429_, lean_object* v___x_4430_, lean_object* v___x_4431_, lean_object* v___x_4432_, lean_object* v_toMonadRef_4433_, lean_object* v___f_4434_, lean_object* v_next_4435_, lean_object* v_acc_4436_, lean_object* v_h_4437_, lean_object* v_G_4438_, lean_object* v___y_4439_, lean_object* v___y_4440_, lean_object* v___y_4441_, lean_object* v___y_4442_, lean_object* v___y_4443_, lean_object* v___y_4444_, lean_object* v___y_4445_, lean_object* v___y_4446_, lean_object* v___y_4447_, lean_object* v___y_4448_, lean_object* v___y_4449_){
_start:
{
lean_object* v___y_4452_; uint8_t v___x_4474_; 
v___x_4474_ = lean_nat_dec_lt(v_next_4435_, v___x_4425_);
if (v___x_4474_ == 0)
{
lean_object* v___x_4475_; 
lean_dec_ref(v_G_4438_);
lean_dec(v___f_4434_);
lean_dec_ref(v_toMonadRef_4433_);
lean_dec_ref(v___x_4432_);
lean_dec_ref(v___x_4431_);
lean_dec(v___x_4430_);
lean_dec_ref(v_config_4429_);
lean_dec_ref(v_methods_4428_);
v___x_4475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4475_, 0, v_acc_4436_);
return v___x_4475_;
}
else
{
lean_object* v_snd_4476_; lean_object* v___x_4478_; uint8_t v_isShared_4479_; uint8_t v_isSharedCheck_4548_; 
v_snd_4476_ = lean_ctor_get(v_acc_4436_, 1);
v_isSharedCheck_4548_ = !lean_is_exclusive(v_acc_4436_);
if (v_isSharedCheck_4548_ == 0)
{
lean_object* v_unused_4549_; 
v_unused_4549_ = lean_ctor_get(v_acc_4436_, 0);
lean_dec(v_unused_4549_);
v___x_4478_ = v_acc_4436_;
v_isShared_4479_ = v_isSharedCheck_4548_;
goto v_resetjp_4477_;
}
else
{
lean_inc(v_snd_4476_);
lean_dec(v_acc_4436_);
v___x_4478_ = lean_box(0);
v_isShared_4479_ = v_isSharedCheck_4548_;
goto v_resetjp_4477_;
}
v_resetjp_4477_:
{
lean_object* v___x_4480_; lean_object* v___x_4481_; 
v___x_4480_ = lean_array_fget_borrowed(v_hypotheses_4426_, v_next_4435_);
lean_inc(v___x_4480_);
v___x_4481_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(v_cacheId_4427_, v_methods_4428_, v_config_4429_, v___x_4480_, v___y_4440_, v___y_4444_, v___y_4445_, v___y_4446_, v___y_4447_, v___y_4448_, v___y_4449_);
if (lean_obj_tag(v___x_4481_) == 0)
{
lean_object* v_a_4482_; lean_object* v_type_4483_; lean_object* v_value_4484_; uint8_t v___x_4485_; 
v_a_4482_ = lean_ctor_get(v___x_4481_, 0);
lean_inc(v_a_4482_);
lean_dec_ref_known(v___x_4481_, 1);
v_type_4483_ = lean_ctor_get(v_a_4482_, 1);
v_value_4484_ = lean_ctor_get(v_a_4482_, 2);
v___x_4485_ = l_Lean_Expr_isFalse(v_type_4483_);
if (v___x_4485_ == 0)
{
lean_object* v_type_4486_; lean_object* v___f_4487_; uint8_t v___x_4488_; 
lean_del_object(v___x_4478_);
v_type_4486_ = lean_ctor_get(v___x_4480_, 1);
lean_inc(v___x_4430_);
lean_inc(v_a_4482_);
lean_inc(v_snd_4476_);
v___f_4487_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0___boxed), 16, 3);
lean_closure_set(v___f_4487_, 0, v_snd_4476_);
lean_closure_set(v___f_4487_, 1, v_a_4482_);
lean_closure_set(v___f_4487_, 2, v___x_4430_);
v___x_4488_ = lean_expr_eqv(v_type_4486_, v_type_4483_);
if (v___x_4488_ == 0)
{
lean_object* v_toCold_4489_; lean_object* v_options_4490_; lean_object* v_inheritedTraceOptions_4491_; uint8_t v_hasTrace_4492_; 
lean_inc_ref(v_type_4483_);
lean_dec(v_a_4482_);
lean_dec(v_snd_4476_);
lean_dec(v___x_4430_);
v_toCold_4489_ = lean_ctor_get(v___y_4448_, 0);
v_options_4490_ = lean_ctor_get(v_toCold_4489_, 2);
v_inheritedTraceOptions_4491_ = lean_ctor_get(v_toCold_4489_, 11);
v_hasTrace_4492_ = lean_ctor_get_uint8(v_options_4490_, sizeof(void*)*1);
if (v_hasTrace_4492_ == 0)
{
lean_dec_ref(v_type_4483_);
lean_dec(v___f_4434_);
lean_dec_ref(v_toMonadRef_4433_);
lean_dec_ref(v___x_4432_);
lean_dec_ref(v___x_4431_);
goto v___jp_4493_;
}
else
{
lean_object* v___x_4496_; lean_object* v___x_4497_; uint8_t v___x_4498_; 
v___x_4496_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_4497_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_4498_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4491_, v_options_4490_, v___x_4497_);
if (v___x_4498_ == 0)
{
lean_dec_ref(v_type_4483_);
lean_dec(v___f_4434_);
lean_dec_ref(v_toMonadRef_4433_);
lean_dec_ref(v___x_4432_);
lean_dec_ref(v___x_4431_);
goto v___jp_4493_;
}
else
{
lean_object* v___x_4499_; lean_object* v___x_4500_; lean_object* v___x_4501_; lean_object* v___x_4502_; lean_object* v___x_4503_; lean_object* v___x_22180__overap_4504_; lean_object* v___x_4505_; 
lean_inc_ref(v_type_4486_);
v___x_4499_ = l_Lean_MessageData_ofExpr(v_type_4486_);
v___x_4500_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1);
v___x_4501_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4501_, 0, v___x_4499_);
lean_ctor_set(v___x_4501_, 1, v___x_4500_);
v___x_4502_ = l_Lean_MessageData_ofExpr(v_type_4483_);
v___x_4503_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4503_, 0, v___x_4501_);
lean_ctor_set(v___x_4503_, 1, v___x_4502_);
v___x_22180__overap_4504_ = l_Lean_addTrace___redArg(v___x_4431_, v___x_4432_, v_toMonadRef_4433_, v___f_4434_, v___x_4496_, v___x_4503_);
lean_inc(v___y_4449_);
lean_inc_ref(v___y_4448_);
lean_inc(v___y_4447_);
lean_inc_ref(v___y_4446_);
lean_inc(v___y_4445_);
lean_inc_ref(v___y_4444_);
lean_inc(v___y_4443_);
lean_inc_ref(v___y_4442_);
lean_inc(v___y_4441_);
lean_inc(v___y_4440_);
lean_inc_ref(v___y_4439_);
v___x_4505_ = lean_apply_12(v___x_22180__overap_4504_, v___y_4439_, v___y_4440_, v___y_4441_, v___y_4442_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_, v___y_4447_, v___y_4448_, v___y_4449_, lean_box(0));
if (lean_obj_tag(v___x_4505_) == 0)
{
lean_object* v_a_4506_; lean_object* v___x_4507_; 
v_a_4506_ = lean_ctor_get(v___x_4505_, 0);
lean_inc(v_a_4506_);
lean_dec_ref_known(v___x_4505_, 1);
v___x_4507_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1(v___x_4474_, v___f_4487_, v_a_4506_, v___y_4439_, v___y_4440_, v___y_4441_, v___y_4442_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_, v___y_4447_, v___y_4448_, v___y_4449_);
v___y_4452_ = v___x_4507_;
goto v___jp_4451_;
}
else
{
lean_object* v_a_4508_; lean_object* v___x_4510_; uint8_t v_isShared_4511_; uint8_t v_isSharedCheck_4515_; 
lean_dec_ref(v___f_4487_);
lean_dec_ref(v_G_4438_);
v_a_4508_ = lean_ctor_get(v___x_4505_, 0);
v_isSharedCheck_4515_ = !lean_is_exclusive(v___x_4505_);
if (v_isSharedCheck_4515_ == 0)
{
v___x_4510_ = v___x_4505_;
v_isShared_4511_ = v_isSharedCheck_4515_;
goto v_resetjp_4509_;
}
else
{
lean_inc(v_a_4508_);
lean_dec(v___x_4505_);
v___x_4510_ = lean_box(0);
v_isShared_4511_ = v_isSharedCheck_4515_;
goto v_resetjp_4509_;
}
v_resetjp_4509_:
{
lean_object* v___x_4513_; 
if (v_isShared_4511_ == 0)
{
v___x_4513_ = v___x_4510_;
goto v_reusejp_4512_;
}
else
{
lean_object* v_reuseFailAlloc_4514_; 
v_reuseFailAlloc_4514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4514_, 0, v_a_4508_);
v___x_4513_ = v_reuseFailAlloc_4514_;
goto v_reusejp_4512_;
}
v_reusejp_4512_:
{
return v___x_4513_;
}
}
}
}
}
v___jp_4493_:
{
lean_object* v___x_4494_; lean_object* v___x_4495_; 
v___x_4494_ = lean_box(0);
v___x_4495_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__1(v___x_4474_, v___f_4487_, v___x_4494_, v___y_4439_, v___y_4440_, v___y_4441_, v___y_4442_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_, v___y_4447_, v___y_4448_, v___y_4449_);
v___y_4452_ = v___x_4495_;
goto v___jp_4451_;
}
}
else
{
lean_object* v___x_4516_; lean_object* v___x_4517_; 
lean_dec_ref(v___f_4487_);
lean_dec(v___f_4434_);
lean_dec_ref(v_toMonadRef_4433_);
lean_dec_ref(v___x_4432_);
lean_dec_ref(v___x_4431_);
v___x_4516_ = lean_box(0);
v___x_4517_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyps___lam__0(v_snd_4476_, v_a_4482_, v___x_4430_, v___x_4516_, v___y_4439_, v___y_4440_, v___y_4441_, v___y_4442_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_, v___y_4447_, v___y_4448_, v___y_4449_);
v___y_4452_ = v___x_4517_;
goto v___jp_4451_;
}
}
else
{
lean_object* v___x_4518_; 
lean_inc_ref(v_value_4484_);
lean_dec(v_a_4482_);
lean_dec_ref(v_G_4438_);
lean_dec(v___f_4434_);
lean_dec_ref(v_toMonadRef_4433_);
lean_dec_ref(v___x_4432_);
lean_dec_ref(v___x_4431_);
lean_dec(v___x_4430_);
v___x_4518_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(v_value_4484_, v___y_4440_, v___y_4441_, v___y_4442_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_, v___y_4447_, v___y_4448_, v___y_4449_);
if (lean_obj_tag(v___x_4518_) == 0)
{
lean_object* v___x_4520_; uint8_t v_isShared_4521_; uint8_t v_isSharedCheck_4530_; 
v_isSharedCheck_4530_ = !lean_is_exclusive(v___x_4518_);
if (v_isSharedCheck_4530_ == 0)
{
lean_object* v_unused_4531_; 
v_unused_4531_ = lean_ctor_get(v___x_4518_, 0);
lean_dec(v_unused_4531_);
v___x_4520_ = v___x_4518_;
v_isShared_4521_ = v_isSharedCheck_4530_;
goto v_resetjp_4519_;
}
else
{
lean_dec(v___x_4518_);
v___x_4520_ = lean_box(0);
v_isShared_4521_ = v_isSharedCheck_4530_;
goto v_resetjp_4519_;
}
v_resetjp_4519_:
{
lean_object* v___x_4522_; lean_object* v___x_4523_; lean_object* v___x_4525_; 
v___x_4522_ = lean_box(v___x_4474_);
v___x_4523_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4523_, 0, v___x_4522_);
if (v_isShared_4479_ == 0)
{
lean_ctor_set(v___x_4478_, 0, v___x_4523_);
v___x_4525_ = v___x_4478_;
goto v_reusejp_4524_;
}
else
{
lean_object* v_reuseFailAlloc_4529_; 
v_reuseFailAlloc_4529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4529_, 0, v___x_4523_);
lean_ctor_set(v_reuseFailAlloc_4529_, 1, v_snd_4476_);
v___x_4525_ = v_reuseFailAlloc_4529_;
goto v_reusejp_4524_;
}
v_reusejp_4524_:
{
lean_object* v___x_4527_; 
if (v_isShared_4521_ == 0)
{
lean_ctor_set(v___x_4520_, 0, v___x_4525_);
v___x_4527_ = v___x_4520_;
goto v_reusejp_4526_;
}
else
{
lean_object* v_reuseFailAlloc_4528_; 
v_reuseFailAlloc_4528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4528_, 0, v___x_4525_);
v___x_4527_ = v_reuseFailAlloc_4528_;
goto v_reusejp_4526_;
}
v_reusejp_4526_:
{
return v___x_4527_;
}
}
}
}
else
{
lean_object* v_a_4532_; lean_object* v___x_4534_; uint8_t v_isShared_4535_; uint8_t v_isSharedCheck_4539_; 
lean_del_object(v___x_4478_);
lean_dec(v_snd_4476_);
v_a_4532_ = lean_ctor_get(v___x_4518_, 0);
v_isSharedCheck_4539_ = !lean_is_exclusive(v___x_4518_);
if (v_isSharedCheck_4539_ == 0)
{
v___x_4534_ = v___x_4518_;
v_isShared_4535_ = v_isSharedCheck_4539_;
goto v_resetjp_4533_;
}
else
{
lean_inc(v_a_4532_);
lean_dec(v___x_4518_);
v___x_4534_ = lean_box(0);
v_isShared_4535_ = v_isSharedCheck_4539_;
goto v_resetjp_4533_;
}
v_resetjp_4533_:
{
lean_object* v___x_4537_; 
if (v_isShared_4535_ == 0)
{
v___x_4537_ = v___x_4534_;
goto v_reusejp_4536_;
}
else
{
lean_object* v_reuseFailAlloc_4538_; 
v_reuseFailAlloc_4538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4538_, 0, v_a_4532_);
v___x_4537_ = v_reuseFailAlloc_4538_;
goto v_reusejp_4536_;
}
v_reusejp_4536_:
{
return v___x_4537_;
}
}
}
}
}
else
{
lean_object* v_a_4540_; lean_object* v___x_4542_; uint8_t v_isShared_4543_; uint8_t v_isSharedCheck_4547_; 
lean_del_object(v___x_4478_);
lean_dec(v_snd_4476_);
lean_dec_ref(v_G_4438_);
lean_dec(v___f_4434_);
lean_dec_ref(v_toMonadRef_4433_);
lean_dec_ref(v___x_4432_);
lean_dec_ref(v___x_4431_);
lean_dec(v___x_4430_);
v_a_4540_ = lean_ctor_get(v___x_4481_, 0);
v_isSharedCheck_4547_ = !lean_is_exclusive(v___x_4481_);
if (v_isSharedCheck_4547_ == 0)
{
v___x_4542_ = v___x_4481_;
v_isShared_4543_ = v_isSharedCheck_4547_;
goto v_resetjp_4541_;
}
else
{
lean_inc(v_a_4540_);
lean_dec(v___x_4481_);
v___x_4542_ = lean_box(0);
v_isShared_4543_ = v_isSharedCheck_4547_;
goto v_resetjp_4541_;
}
v_resetjp_4541_:
{
lean_object* v___x_4545_; 
if (v_isShared_4543_ == 0)
{
v___x_4545_ = v___x_4542_;
goto v_reusejp_4544_;
}
else
{
lean_object* v_reuseFailAlloc_4546_; 
v_reuseFailAlloc_4546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4546_, 0, v_a_4540_);
v___x_4545_ = v_reuseFailAlloc_4546_;
goto v_reusejp_4544_;
}
v_reusejp_4544_:
{
return v___x_4545_;
}
}
}
}
}
v___jp_4451_:
{
if (lean_obj_tag(v___y_4452_) == 0)
{
lean_object* v_a_4453_; lean_object* v___x_4455_; uint8_t v_isShared_4456_; uint8_t v_isSharedCheck_4465_; 
v_a_4453_ = lean_ctor_get(v___y_4452_, 0);
v_isSharedCheck_4465_ = !lean_is_exclusive(v___y_4452_);
if (v_isSharedCheck_4465_ == 0)
{
v___x_4455_ = v___y_4452_;
v_isShared_4456_ = v_isSharedCheck_4465_;
goto v_resetjp_4454_;
}
else
{
lean_inc(v_a_4453_);
lean_dec(v___y_4452_);
v___x_4455_ = lean_box(0);
v_isShared_4456_ = v_isSharedCheck_4465_;
goto v_resetjp_4454_;
}
v_resetjp_4454_:
{
if (lean_obj_tag(v_a_4453_) == 0)
{
lean_object* v_a_4457_; lean_object* v___x_4459_; 
lean_dec_ref(v_G_4438_);
v_a_4457_ = lean_ctor_get(v_a_4453_, 0);
lean_inc(v_a_4457_);
lean_dec_ref_known(v_a_4453_, 1);
if (v_isShared_4456_ == 0)
{
lean_ctor_set(v___x_4455_, 0, v_a_4457_);
v___x_4459_ = v___x_4455_;
goto v_reusejp_4458_;
}
else
{
lean_object* v_reuseFailAlloc_4460_; 
v_reuseFailAlloc_4460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4460_, 0, v_a_4457_);
v___x_4459_ = v_reuseFailAlloc_4460_;
goto v_reusejp_4458_;
}
v_reusejp_4458_:
{
return v___x_4459_;
}
}
else
{
lean_object* v_a_4461_; lean_object* v___x_4462_; lean_object* v___x_4463_; lean_object* v___x_4464_; 
lean_del_object(v___x_4455_);
v_a_4461_ = lean_ctor_get(v_a_4453_, 0);
lean_inc(v_a_4461_);
lean_dec_ref_known(v_a_4453_, 1);
v___x_4462_ = lean_unsigned_to_nat(1u);
v___x_4463_ = lean_nat_add(v_next_4435_, v___x_4462_);
lean_inc(v___y_4449_);
lean_inc_ref(v___y_4448_);
lean_inc(v___y_4447_);
lean_inc_ref(v___y_4446_);
lean_inc(v___y_4445_);
lean_inc_ref(v___y_4444_);
lean_inc(v___y_4443_);
lean_inc_ref(v___y_4442_);
lean_inc(v___y_4441_);
lean_inc(v___y_4440_);
lean_inc_ref(v___y_4439_);
v___x_4464_ = lean_apply_16(v_G_4438_, v___x_4463_, v_a_4461_, lean_box(0), lean_box(0), v___y_4439_, v___y_4440_, v___y_4441_, v___y_4442_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_, v___y_4447_, v___y_4448_, v___y_4449_, lean_box(0));
return v___x_4464_;
}
}
}
else
{
lean_object* v_a_4466_; lean_object* v___x_4468_; uint8_t v_isShared_4469_; uint8_t v_isSharedCheck_4473_; 
lean_dec_ref(v_G_4438_);
v_a_4466_ = lean_ctor_get(v___y_4452_, 0);
v_isSharedCheck_4473_ = !lean_is_exclusive(v___y_4452_);
if (v_isSharedCheck_4473_ == 0)
{
v___x_4468_ = v___y_4452_;
v_isShared_4469_ = v_isSharedCheck_4473_;
goto v_resetjp_4467_;
}
else
{
lean_inc(v_a_4466_);
lean_dec(v___y_4452_);
v___x_4468_ = lean_box(0);
v_isShared_4469_ = v_isSharedCheck_4473_;
goto v_resetjp_4467_;
}
v_resetjp_4467_:
{
lean_object* v___x_4471_; 
if (v_isShared_4469_ == 0)
{
v___x_4471_ = v___x_4468_;
goto v_reusejp_4470_;
}
else
{
lean_object* v_reuseFailAlloc_4472_; 
v_reuseFailAlloc_4472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4472_, 0, v_a_4466_);
v___x_4471_ = v_reuseFailAlloc_4472_;
goto v_reusejp_4470_;
}
v_reusejp_4470_:
{
return v___x_4471_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps___lam__2___boxed(lean_object** _args){
lean_object* v___x_4550_ = _args[0];
lean_object* v_hypotheses_4551_ = _args[1];
lean_object* v_cacheId_4552_ = _args[2];
lean_object* v_methods_4553_ = _args[3];
lean_object* v_config_4554_ = _args[4];
lean_object* v___x_4555_ = _args[5];
lean_object* v___x_4556_ = _args[6];
lean_object* v___x_4557_ = _args[7];
lean_object* v_toMonadRef_4558_ = _args[8];
lean_object* v___f_4559_ = _args[9];
lean_object* v_next_4560_ = _args[10];
lean_object* v_acc_4561_ = _args[11];
lean_object* v_h_4562_ = _args[12];
lean_object* v_G_4563_ = _args[13];
lean_object* v___y_4564_ = _args[14];
lean_object* v___y_4565_ = _args[15];
lean_object* v___y_4566_ = _args[16];
lean_object* v___y_4567_ = _args[17];
lean_object* v___y_4568_ = _args[18];
lean_object* v___y_4569_ = _args[19];
lean_object* v___y_4570_ = _args[20];
lean_object* v___y_4571_ = _args[21];
lean_object* v___y_4572_ = _args[22];
lean_object* v___y_4573_ = _args[23];
lean_object* v___y_4574_ = _args[24];
lean_object* v___y_4575_ = _args[25];
_start:
{
uint8_t v_cacheId_boxed_4576_; lean_object* v_res_4577_; 
v_cacheId_boxed_4576_ = lean_unbox(v_cacheId_4552_);
v_res_4577_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps___lam__2(v___x_4550_, v_hypotheses_4551_, v_cacheId_boxed_4576_, v_methods_4553_, v_config_4554_, v___x_4555_, v___x_4556_, v___x_4557_, v_toMonadRef_4558_, v___f_4559_, v_next_4560_, v_acc_4561_, v_h_4562_, v_G_4563_, v___y_4564_, v___y_4565_, v___y_4566_, v___y_4567_, v___y_4568_, v___y_4569_, v___y_4570_, v___y_4571_, v___y_4572_, v___y_4573_, v___y_4574_);
lean_dec(v___y_4574_);
lean_dec_ref(v___y_4573_);
lean_dec(v___y_4572_);
lean_dec_ref(v___y_4571_);
lean_dec(v___y_4570_);
lean_dec_ref(v___y_4569_);
lean_dec(v___y_4568_);
lean_dec_ref(v___y_4567_);
lean_dec(v___y_4566_);
lean_dec(v___y_4565_);
lean_dec_ref(v___y_4564_);
lean_dec(v_next_4560_);
lean_dec_ref(v_hypotheses_4551_);
lean_dec(v___x_4550_);
return v_res_4577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps(uint8_t v_cacheId_4578_, lean_object* v_methods_4579_, lean_object* v_config_4580_, lean_object* v_a_4581_, lean_object* v_a_4582_, lean_object* v_a_4583_, lean_object* v_a_4584_, lean_object* v_a_4585_, lean_object* v_a_4586_, lean_object* v_a_4587_, lean_object* v_a_4588_, lean_object* v_a_4589_, lean_object* v_a_4590_, lean_object* v_a_4591_){
_start:
{
lean_object* v___x_4593_; lean_object* v_toApplicative_4594_; lean_object* v_toFunctor_4595_; lean_object* v_toSeq_4596_; lean_object* v_toSeqLeft_4597_; lean_object* v_toSeqRight_4598_; lean_object* v___f_4599_; lean_object* v___f_4600_; lean_object* v___f_4601_; lean_object* v___f_4602_; lean_object* v___x_4603_; lean_object* v___f_4604_; lean_object* v___f_4605_; lean_object* v___f_4606_; lean_object* v___x_4607_; lean_object* v___x_4608_; lean_object* v___x_4609_; lean_object* v_toApplicative_4610_; lean_object* v___x_4612_; uint8_t v_isShared_4613_; uint8_t v_isSharedCheck_4698_; 
v___x_4593_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3);
v_toApplicative_4594_ = lean_ctor_get(v___x_4593_, 0);
v_toFunctor_4595_ = lean_ctor_get(v_toApplicative_4594_, 0);
v_toSeq_4596_ = lean_ctor_get(v_toApplicative_4594_, 2);
v_toSeqLeft_4597_ = lean_ctor_get(v_toApplicative_4594_, 3);
v_toSeqRight_4598_ = lean_ctor_get(v_toApplicative_4594_, 4);
v___f_4599_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__4));
v___f_4600_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__5));
lean_inc_ref_n(v_toFunctor_4595_, 2);
v___f_4601_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_4601_, 0, v_toFunctor_4595_);
v___f_4602_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4602_, 0, v_toFunctor_4595_);
v___x_4603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4603_, 0, v___f_4601_);
lean_ctor_set(v___x_4603_, 1, v___f_4602_);
lean_inc(v_toSeqRight_4598_);
v___f_4604_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4604_, 0, v_toSeqRight_4598_);
lean_inc(v_toSeqLeft_4597_);
v___f_4605_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_4605_, 0, v_toSeqLeft_4597_);
lean_inc(v_toSeq_4596_);
v___f_4606_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4606_, 0, v_toSeq_4596_);
v___x_4607_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4607_, 0, v___x_4603_);
lean_ctor_set(v___x_4607_, 1, v___f_4599_);
lean_ctor_set(v___x_4607_, 2, v___f_4606_);
lean_ctor_set(v___x_4607_, 3, v___f_4605_);
lean_ctor_set(v___x_4607_, 4, v___f_4604_);
v___x_4608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4608_, 0, v___x_4607_);
lean_ctor_set(v___x_4608_, 1, v___f_4600_);
v___x_4609_ = l_StateRefT_x27_instMonad___redArg(v___x_4608_);
v_toApplicative_4610_ = lean_ctor_get(v___x_4609_, 0);
v_isSharedCheck_4698_ = !lean_is_exclusive(v___x_4609_);
if (v_isSharedCheck_4698_ == 0)
{
lean_object* v_unused_4699_; 
v_unused_4699_ = lean_ctor_get(v___x_4609_, 1);
lean_dec(v_unused_4699_);
v___x_4612_ = v___x_4609_;
v_isShared_4613_ = v_isSharedCheck_4698_;
goto v_resetjp_4611_;
}
else
{
lean_inc(v_toApplicative_4610_);
lean_dec(v___x_4609_);
v___x_4612_ = lean_box(0);
v_isShared_4613_ = v_isSharedCheck_4698_;
goto v_resetjp_4611_;
}
v_resetjp_4611_:
{
lean_object* v_toFunctor_4614_; lean_object* v_toSeq_4615_; lean_object* v_toSeqLeft_4616_; lean_object* v_toSeqRight_4617_; lean_object* v___x_4619_; uint8_t v_isShared_4620_; uint8_t v_isSharedCheck_4696_; 
v_toFunctor_4614_ = lean_ctor_get(v_toApplicative_4610_, 0);
v_toSeq_4615_ = lean_ctor_get(v_toApplicative_4610_, 2);
v_toSeqLeft_4616_ = lean_ctor_get(v_toApplicative_4610_, 3);
v_toSeqRight_4617_ = lean_ctor_get(v_toApplicative_4610_, 4);
v_isSharedCheck_4696_ = !lean_is_exclusive(v_toApplicative_4610_);
if (v_isSharedCheck_4696_ == 0)
{
lean_object* v_unused_4697_; 
v_unused_4697_ = lean_ctor_get(v_toApplicative_4610_, 1);
lean_dec(v_unused_4697_);
v___x_4619_ = v_toApplicative_4610_;
v_isShared_4620_ = v_isSharedCheck_4696_;
goto v_resetjp_4618_;
}
else
{
lean_inc(v_toSeqRight_4617_);
lean_inc(v_toSeqLeft_4616_);
lean_inc(v_toSeq_4615_);
lean_inc(v_toFunctor_4614_);
lean_dec(v_toApplicative_4610_);
v___x_4619_ = lean_box(0);
v_isShared_4620_ = v_isSharedCheck_4696_;
goto v_resetjp_4618_;
}
v_resetjp_4618_:
{
lean_object* v___f_4621_; lean_object* v___f_4622_; lean_object* v___f_4623_; lean_object* v___f_4624_; lean_object* v___x_4625_; lean_object* v___f_4626_; lean_object* v___f_4627_; lean_object* v___f_4628_; lean_object* v___x_4630_; 
v___f_4621_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__6));
v___f_4622_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__7));
lean_inc_ref(v_toFunctor_4614_);
v___f_4623_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_4623_, 0, v_toFunctor_4614_);
v___f_4624_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4624_, 0, v_toFunctor_4614_);
v___x_4625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4625_, 0, v___f_4623_);
lean_ctor_set(v___x_4625_, 1, v___f_4624_);
v___f_4626_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4626_, 0, v_toSeqRight_4617_);
v___f_4627_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_4627_, 0, v_toSeqLeft_4616_);
v___f_4628_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4628_, 0, v_toSeq_4615_);
if (v_isShared_4620_ == 0)
{
lean_ctor_set(v___x_4619_, 4, v___f_4626_);
lean_ctor_set(v___x_4619_, 3, v___f_4627_);
lean_ctor_set(v___x_4619_, 2, v___f_4628_);
lean_ctor_set(v___x_4619_, 1, v___f_4621_);
lean_ctor_set(v___x_4619_, 0, v___x_4625_);
v___x_4630_ = v___x_4619_;
goto v_reusejp_4629_;
}
else
{
lean_object* v_reuseFailAlloc_4695_; 
v_reuseFailAlloc_4695_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4695_, 0, v___x_4625_);
lean_ctor_set(v_reuseFailAlloc_4695_, 1, v___f_4621_);
lean_ctor_set(v_reuseFailAlloc_4695_, 2, v___f_4628_);
lean_ctor_set(v_reuseFailAlloc_4695_, 3, v___f_4627_);
lean_ctor_set(v_reuseFailAlloc_4695_, 4, v___f_4626_);
v___x_4630_ = v_reuseFailAlloc_4695_;
goto v_reusejp_4629_;
}
v_reusejp_4629_:
{
lean_object* v___x_4632_; 
if (v_isShared_4613_ == 0)
{
lean_ctor_set(v___x_4612_, 1, v___f_4622_);
lean_ctor_set(v___x_4612_, 0, v___x_4630_);
v___x_4632_ = v___x_4612_;
goto v_reusejp_4631_;
}
else
{
lean_object* v_reuseFailAlloc_4694_; 
v_reuseFailAlloc_4694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4694_, 0, v___x_4630_);
lean_ctor_set(v_reuseFailAlloc_4694_, 1, v___f_4622_);
v___x_4632_ = v_reuseFailAlloc_4694_;
goto v_reusejp_4631_;
}
v_reusejp_4631_:
{
lean_object* v___x_4633_; lean_object* v___x_4634_; lean_object* v___x_4635_; lean_object* v___x_4636_; lean_object* v___x_4637_; lean_object* v___x_4638_; lean_object* v___x_4639_; lean_object* v___x_4640_; lean_object* v_toMonadRef_4641_; lean_object* v___f_4642_; lean_object* v___x_4643_; lean_object* v___x_4644_; lean_object* v_hypotheses_4645_; lean_object* v___x_4646_; lean_object* v_newHyps_4647_; lean_object* v___x_4648_; lean_object* v___x_4649_; lean_object* v___x_4650_; lean_object* v___f_4651_; lean_object* v___x_4652_; lean_object* v___x_22078__overap_4653_; lean_object* v___x_4654_; 
v___x_4633_ = l_StateRefT_x27_instMonad___redArg(v___x_4632_);
v___x_4634_ = l_ReaderT_instMonad___redArg(v___x_4633_);
v___x_4635_ = l_StateRefT_x27_instMonad___redArg(v___x_4634_);
v___x_4636_ = l_ReaderT_instMonad___redArg(v___x_4635_);
v___x_4637_ = l_ReaderT_instMonad___redArg(v___x_4636_);
v___x_4638_ = l_StateRefT_x27_instMonad___redArg(v___x_4637_);
v___x_4639_ = l_ReaderT_instMonad___redArg(v___x_4638_);
v___x_4640_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21);
v_toMonadRef_4641_ = lean_ctor_get(v___x_4640_, 0);
v___f_4642_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35);
v___x_4643_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10);
v___x_4644_ = lean_st_ref_get(v_a_4582_);
v_hypotheses_4645_ = lean_ctor_get(v___x_4644_, 3);
lean_inc_ref(v_hypotheses_4645_);
lean_dec(v___x_4644_);
v___x_4646_ = lean_array_get_size(v_hypotheses_4645_);
v_newHyps_4647_ = lean_mk_empty_array_with_capacity(v___x_4646_);
v___x_4648_ = lean_unsigned_to_nat(0u);
v___x_4649_ = lean_box(0);
v___x_4650_ = lean_box(v_cacheId_4578_);
lean_inc_ref(v_toMonadRef_4641_);
v___f_4651_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps___lam__2___boxed), 26, 10);
lean_closure_set(v___f_4651_, 0, v___x_4646_);
lean_closure_set(v___f_4651_, 1, v_hypotheses_4645_);
lean_closure_set(v___f_4651_, 2, v___x_4650_);
lean_closure_set(v___f_4651_, 3, v_methods_4579_);
lean_closure_set(v___f_4651_, 4, v_config_4580_);
lean_closure_set(v___f_4651_, 5, v___x_4649_);
lean_closure_set(v___f_4651_, 6, v___x_4639_);
lean_closure_set(v___f_4651_, 7, v___x_4643_);
lean_closure_set(v___f_4651_, 8, v_toMonadRef_4641_);
lean_closure_set(v___f_4651_, 9, v___f_4642_);
v___x_4652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4652_, 0, v___x_4649_);
lean_ctor_set(v___x_4652_, 1, v_newHyps_4647_);
v___x_22078__overap_4653_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_4651_, v___x_4648_, v___x_4652_, lean_box(0));
lean_inc(v_a_4591_);
lean_inc_ref(v_a_4590_);
lean_inc(v_a_4589_);
lean_inc_ref(v_a_4588_);
lean_inc(v_a_4587_);
lean_inc_ref(v_a_4586_);
lean_inc(v_a_4585_);
lean_inc_ref(v_a_4584_);
lean_inc(v_a_4583_);
lean_inc(v_a_4582_);
lean_inc_ref(v_a_4581_);
v___x_4654_ = lean_apply_12(v___x_22078__overap_4653_, v_a_4581_, v_a_4582_, v_a_4583_, v_a_4584_, v_a_4585_, v_a_4586_, v_a_4587_, v_a_4588_, v_a_4589_, v_a_4590_, v_a_4591_, lean_box(0));
if (lean_obj_tag(v___x_4654_) == 0)
{
lean_object* v_a_4655_; lean_object* v___x_4657_; uint8_t v_isShared_4658_; uint8_t v_isSharedCheck_4685_; 
v_a_4655_ = lean_ctor_get(v___x_4654_, 0);
v_isSharedCheck_4685_ = !lean_is_exclusive(v___x_4654_);
if (v_isSharedCheck_4685_ == 0)
{
v___x_4657_ = v___x_4654_;
v_isShared_4658_ = v_isSharedCheck_4685_;
goto v_resetjp_4656_;
}
else
{
lean_inc(v_a_4655_);
lean_dec(v___x_4654_);
v___x_4657_ = lean_box(0);
v_isShared_4658_ = v_isSharedCheck_4685_;
goto v_resetjp_4656_;
}
v_resetjp_4656_:
{
lean_object* v_fst_4659_; 
v_fst_4659_ = lean_ctor_get(v_a_4655_, 0);
if (lean_obj_tag(v_fst_4659_) == 0)
{
lean_object* v_snd_4660_; lean_object* v___x_4661_; lean_object* v_caches_4662_; lean_object* v_typeAnalysis_4663_; lean_object* v_target_4664_; uint8_t v_didChange_4665_; lean_object* v_eprBvProblem_4666_; lean_object* v___x_4668_; uint8_t v_isShared_4669_; uint8_t v_isSharedCheck_4679_; 
v_snd_4660_ = lean_ctor_get(v_a_4655_, 1);
lean_inc(v_snd_4660_);
lean_dec(v_a_4655_);
v___x_4661_ = lean_st_ref_take(v_a_4582_);
v_caches_4662_ = lean_ctor_get(v___x_4661_, 0);
v_typeAnalysis_4663_ = lean_ctor_get(v___x_4661_, 1);
v_target_4664_ = lean_ctor_get(v___x_4661_, 2);
v_didChange_4665_ = lean_ctor_get_uint8(v___x_4661_, sizeof(void*)*5);
v_eprBvProblem_4666_ = lean_ctor_get(v___x_4661_, 4);
v_isSharedCheck_4679_ = !lean_is_exclusive(v___x_4661_);
if (v_isSharedCheck_4679_ == 0)
{
lean_object* v_unused_4680_; 
v_unused_4680_ = lean_ctor_get(v___x_4661_, 3);
lean_dec(v_unused_4680_);
v___x_4668_ = v___x_4661_;
v_isShared_4669_ = v_isSharedCheck_4679_;
goto v_resetjp_4667_;
}
else
{
lean_inc(v_eprBvProblem_4666_);
lean_inc(v_target_4664_);
lean_inc(v_typeAnalysis_4663_);
lean_inc(v_caches_4662_);
lean_dec(v___x_4661_);
v___x_4668_ = lean_box(0);
v_isShared_4669_ = v_isSharedCheck_4679_;
goto v_resetjp_4667_;
}
v_resetjp_4667_:
{
lean_object* v___x_4671_; 
if (v_isShared_4669_ == 0)
{
lean_ctor_set(v___x_4668_, 3, v_snd_4660_);
v___x_4671_ = v___x_4668_;
goto v_reusejp_4670_;
}
else
{
lean_object* v_reuseFailAlloc_4678_; 
v_reuseFailAlloc_4678_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4678_, 0, v_caches_4662_);
lean_ctor_set(v_reuseFailAlloc_4678_, 1, v_typeAnalysis_4663_);
lean_ctor_set(v_reuseFailAlloc_4678_, 2, v_target_4664_);
lean_ctor_set(v_reuseFailAlloc_4678_, 3, v_snd_4660_);
lean_ctor_set(v_reuseFailAlloc_4678_, 4, v_eprBvProblem_4666_);
lean_ctor_set_uint8(v_reuseFailAlloc_4678_, sizeof(void*)*5, v_didChange_4665_);
v___x_4671_ = v_reuseFailAlloc_4678_;
goto v_reusejp_4670_;
}
v_reusejp_4670_:
{
lean_object* v___x_4672_; uint8_t v___x_4673_; lean_object* v___x_4674_; lean_object* v___x_4676_; 
v___x_4672_ = lean_st_ref_put(v_a_4582_, v___x_4671_);
v___x_4673_ = 0;
v___x_4674_ = lean_box(v___x_4673_);
if (v_isShared_4658_ == 0)
{
lean_ctor_set(v___x_4657_, 0, v___x_4674_);
v___x_4676_ = v___x_4657_;
goto v_reusejp_4675_;
}
else
{
lean_object* v_reuseFailAlloc_4677_; 
v_reuseFailAlloc_4677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4677_, 0, v___x_4674_);
v___x_4676_ = v_reuseFailAlloc_4677_;
goto v_reusejp_4675_;
}
v_reusejp_4675_:
{
return v___x_4676_;
}
}
}
}
else
{
lean_object* v_val_4681_; lean_object* v___x_4683_; 
lean_inc_ref(v_fst_4659_);
lean_dec(v_a_4655_);
v_val_4681_ = lean_ctor_get(v_fst_4659_, 0);
lean_inc(v_val_4681_);
lean_dec_ref_known(v_fst_4659_, 1);
if (v_isShared_4658_ == 0)
{
lean_ctor_set(v___x_4657_, 0, v_val_4681_);
v___x_4683_ = v___x_4657_;
goto v_reusejp_4682_;
}
else
{
lean_object* v_reuseFailAlloc_4684_; 
v_reuseFailAlloc_4684_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4684_, 0, v_val_4681_);
v___x_4683_ = v_reuseFailAlloc_4684_;
goto v_reusejp_4682_;
}
v_reusejp_4682_:
{
return v___x_4683_;
}
}
}
}
else
{
lean_object* v_a_4686_; lean_object* v___x_4688_; uint8_t v_isShared_4689_; uint8_t v_isSharedCheck_4693_; 
v_a_4686_ = lean_ctor_get(v___x_4654_, 0);
v_isSharedCheck_4693_ = !lean_is_exclusive(v___x_4654_);
if (v_isSharedCheck_4693_ == 0)
{
v___x_4688_ = v___x_4654_;
v_isShared_4689_ = v_isSharedCheck_4693_;
goto v_resetjp_4687_;
}
else
{
lean_inc(v_a_4686_);
lean_dec(v___x_4654_);
v___x_4688_ = lean_box(0);
v_isShared_4689_ = v_isSharedCheck_4693_;
goto v_resetjp_4687_;
}
v_resetjp_4687_:
{
lean_object* v___x_4691_; 
if (v_isShared_4689_ == 0)
{
v___x_4691_ = v___x_4688_;
goto v_reusejp_4690_;
}
else
{
lean_object* v_reuseFailAlloc_4692_; 
v_reuseFailAlloc_4692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4692_, 0, v_a_4686_);
v___x_4691_ = v_reuseFailAlloc_4692_;
goto v_reusejp_4690_;
}
v_reusejp_4690_:
{
return v___x_4691_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps___boxed(lean_object* v_cacheId_4700_, lean_object* v_methods_4701_, lean_object* v_config_4702_, lean_object* v_a_4703_, lean_object* v_a_4704_, lean_object* v_a_4705_, lean_object* v_a_4706_, lean_object* v_a_4707_, lean_object* v_a_4708_, lean_object* v_a_4709_, lean_object* v_a_4710_, lean_object* v_a_4711_, lean_object* v_a_4712_, lean_object* v_a_4713_, lean_object* v_a_4714_){
_start:
{
uint8_t v_cacheId_boxed_4715_; lean_object* v_res_4716_; 
v_cacheId_boxed_4715_ = lean_unbox(v_cacheId_4700_);
v_res_4716_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyps(v_cacheId_boxed_4715_, v_methods_4701_, v_config_4702_, v_a_4703_, v_a_4704_, v_a_4705_, v_a_4706_, v_a_4707_, v_a_4708_, v_a_4709_, v_a_4710_, v_a_4711_, v_a_4712_, v_a_4713_);
lean_dec(v_a_4713_);
lean_dec_ref(v_a_4712_);
lean_dec(v_a_4711_);
lean_dec_ref(v_a_4710_);
lean_dec(v_a_4709_);
lean_dec_ref(v_a_4708_);
lean_dec(v_a_4707_);
lean_dec_ref(v_a_4706_);
lean_dec(v_a_4705_);
lean_dec(v_a_4704_);
lean_dec_ref(v_a_4703_);
return v_res_4716_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0(lean_object* v_msgData_4717_, lean_object* v___y_4718_, lean_object* v___y_4719_, lean_object* v___y_4720_, lean_object* v___y_4721_){
_start:
{
lean_object* v___x_4723_; lean_object* v_env_4724_; uint8_t v___x_4725_; lean_object* v_env_4726_; lean_object* v___x_4727_; lean_object* v_toCold_4728_; lean_object* v_mctx_4729_; lean_object* v_lctx_4730_; lean_object* v_options_4731_; lean_object* v___x_4732_; lean_object* v___x_4733_; lean_object* v___x_4734_; 
v___x_4723_ = lean_st_ref_get(v___y_4721_);
v_env_4724_ = lean_ctor_get(v___x_4723_, 0);
lean_inc_ref(v_env_4724_);
lean_dec(v___x_4723_);
v___x_4725_ = 0;
v_env_4726_ = l_Lean_Environment_setRecordingDeps(v_env_4724_, v___x_4725_);
v___x_4727_ = lean_st_ref_get(v___y_4719_);
v_toCold_4728_ = lean_ctor_get(v___y_4720_, 0);
v_mctx_4729_ = lean_ctor_get(v___x_4727_, 0);
lean_inc_ref(v_mctx_4729_);
lean_dec(v___x_4727_);
v_lctx_4730_ = lean_ctor_get(v___y_4718_, 2);
v_options_4731_ = lean_ctor_get(v_toCold_4728_, 2);
lean_inc_ref(v_options_4731_);
lean_inc_ref(v_lctx_4730_);
v___x_4732_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4732_, 0, v_env_4726_);
lean_ctor_set(v___x_4732_, 1, v_mctx_4729_);
lean_ctor_set(v___x_4732_, 2, v_lctx_4730_);
lean_ctor_set(v___x_4732_, 3, v_options_4731_);
v___x_4733_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_4733_, 0, v___x_4732_);
lean_ctor_set(v___x_4733_, 1, v_msgData_4717_);
v___x_4734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4734_, 0, v___x_4733_);
return v___x_4734_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0___boxed(lean_object* v_msgData_4735_, lean_object* v___y_4736_, lean_object* v___y_4737_, lean_object* v___y_4738_, lean_object* v___y_4739_, lean_object* v___y_4740_){
_start:
{
lean_object* v_res_4741_; 
v_res_4741_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0(v_msgData_4735_, v___y_4736_, v___y_4737_, v___y_4738_, v___y_4739_);
lean_dec(v___y_4739_);
lean_dec_ref(v___y_4738_);
lean_dec(v___y_4737_);
lean_dec_ref(v___y_4736_);
return v_res_4741_;
}
}
static double _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4742_; double v___x_4743_; 
v___x_4742_ = lean_unsigned_to_nat(0u);
v___x_4743_ = lean_float_of_nat(v___x_4742_);
return v___x_4743_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg(lean_object* v_cls_4747_, lean_object* v_msg_4748_, lean_object* v___y_4749_, lean_object* v___y_4750_, lean_object* v___y_4751_, lean_object* v___y_4752_){
_start:
{
lean_object* v_ref_4754_; lean_object* v___x_4755_; lean_object* v_a_4756_; lean_object* v___x_4758_; uint8_t v_isShared_4759_; uint8_t v_isSharedCheck_4801_; 
v_ref_4754_ = lean_ctor_get(v___y_4751_, 2);
v___x_4755_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0(v_msg_4748_, v___y_4749_, v___y_4750_, v___y_4751_, v___y_4752_);
v_a_4756_ = lean_ctor_get(v___x_4755_, 0);
v_isSharedCheck_4801_ = !lean_is_exclusive(v___x_4755_);
if (v_isSharedCheck_4801_ == 0)
{
v___x_4758_ = v___x_4755_;
v_isShared_4759_ = v_isSharedCheck_4801_;
goto v_resetjp_4757_;
}
else
{
lean_inc(v_a_4756_);
lean_dec(v___x_4755_);
v___x_4758_ = lean_box(0);
v_isShared_4759_ = v_isSharedCheck_4801_;
goto v_resetjp_4757_;
}
v_resetjp_4757_:
{
lean_object* v___x_4760_; lean_object* v_traceState_4761_; lean_object* v_env_4762_; lean_object* v_nextMacroScope_4763_; lean_object* v_ngen_4764_; lean_object* v_auxDeclNGen_4765_; lean_object* v_cache_4766_; lean_object* v_recordedDeps_4767_; lean_object* v_messages_4768_; lean_object* v_infoState_4769_; lean_object* v_snapshotTasks_4770_; lean_object* v___x_4772_; uint8_t v_isShared_4773_; uint8_t v_isSharedCheck_4800_; 
v___x_4760_ = lean_st_ref_take(v___y_4752_);
v_traceState_4761_ = lean_ctor_get(v___x_4760_, 4);
v_env_4762_ = lean_ctor_get(v___x_4760_, 0);
v_nextMacroScope_4763_ = lean_ctor_get(v___x_4760_, 1);
v_ngen_4764_ = lean_ctor_get(v___x_4760_, 2);
v_auxDeclNGen_4765_ = lean_ctor_get(v___x_4760_, 3);
v_cache_4766_ = lean_ctor_get(v___x_4760_, 5);
v_recordedDeps_4767_ = lean_ctor_get(v___x_4760_, 6);
v_messages_4768_ = lean_ctor_get(v___x_4760_, 7);
v_infoState_4769_ = lean_ctor_get(v___x_4760_, 8);
v_snapshotTasks_4770_ = lean_ctor_get(v___x_4760_, 9);
v_isSharedCheck_4800_ = !lean_is_exclusive(v___x_4760_);
if (v_isSharedCheck_4800_ == 0)
{
v___x_4772_ = v___x_4760_;
v_isShared_4773_ = v_isSharedCheck_4800_;
goto v_resetjp_4771_;
}
else
{
lean_inc(v_snapshotTasks_4770_);
lean_inc(v_infoState_4769_);
lean_inc(v_messages_4768_);
lean_inc(v_recordedDeps_4767_);
lean_inc(v_cache_4766_);
lean_inc(v_traceState_4761_);
lean_inc(v_auxDeclNGen_4765_);
lean_inc(v_ngen_4764_);
lean_inc(v_nextMacroScope_4763_);
lean_inc(v_env_4762_);
lean_dec(v___x_4760_);
v___x_4772_ = lean_box(0);
v_isShared_4773_ = v_isSharedCheck_4800_;
goto v_resetjp_4771_;
}
v_resetjp_4771_:
{
uint64_t v_tid_4774_; lean_object* v_traces_4775_; lean_object* v___x_4777_; uint8_t v_isShared_4778_; uint8_t v_isSharedCheck_4799_; 
v_tid_4774_ = lean_ctor_get_uint64(v_traceState_4761_, sizeof(void*)*1);
v_traces_4775_ = lean_ctor_get(v_traceState_4761_, 0);
v_isSharedCheck_4799_ = !lean_is_exclusive(v_traceState_4761_);
if (v_isSharedCheck_4799_ == 0)
{
v___x_4777_ = v_traceState_4761_;
v_isShared_4778_ = v_isSharedCheck_4799_;
goto v_resetjp_4776_;
}
else
{
lean_inc(v_traces_4775_);
lean_dec(v_traceState_4761_);
v___x_4777_ = lean_box(0);
v_isShared_4778_ = v_isSharedCheck_4799_;
goto v_resetjp_4776_;
}
v_resetjp_4776_:
{
lean_object* v___x_4779_; lean_object* v___x_4780_; double v___x_4781_; uint8_t v___x_4782_; lean_object* v___x_4783_; lean_object* v___x_4784_; lean_object* v___x_4785_; lean_object* v___x_4786_; lean_object* v___x_4787_; lean_object* v___x_4788_; lean_object* v___x_4790_; 
v___x_4779_ = lean_box(0);
v___x_4780_ = lean_box(0);
v___x_4781_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0);
v___x_4782_ = 0;
v___x_4783_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__1));
v___x_4784_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4784_, 0, v_cls_4747_);
lean_ctor_set(v___x_4784_, 1, v___x_4780_);
lean_ctor_set(v___x_4784_, 2, v___x_4783_);
lean_ctor_set_float(v___x_4784_, sizeof(void*)*3, v___x_4781_);
lean_ctor_set_float(v___x_4784_, sizeof(void*)*3 + 8, v___x_4781_);
lean_ctor_set_uint8(v___x_4784_, sizeof(void*)*3 + 16, v___x_4782_);
v___x_4785_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__2));
v___x_4786_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_4786_, 0, v___x_4784_);
lean_ctor_set(v___x_4786_, 1, v_a_4756_);
lean_ctor_set(v___x_4786_, 2, v___x_4785_);
lean_inc(v_ref_4754_);
v___x_4787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4787_, 0, v_ref_4754_);
lean_ctor_set(v___x_4787_, 1, v___x_4786_);
v___x_4788_ = l_Lean_PersistentArray_push___redArg(v_traces_4775_, v___x_4787_);
if (v_isShared_4778_ == 0)
{
lean_ctor_set(v___x_4777_, 0, v___x_4788_);
v___x_4790_ = v___x_4777_;
goto v_reusejp_4789_;
}
else
{
lean_object* v_reuseFailAlloc_4798_; 
v_reuseFailAlloc_4798_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4798_, 0, v___x_4788_);
lean_ctor_set_uint64(v_reuseFailAlloc_4798_, sizeof(void*)*1, v_tid_4774_);
v___x_4790_ = v_reuseFailAlloc_4798_;
goto v_reusejp_4789_;
}
v_reusejp_4789_:
{
lean_object* v___x_4792_; 
if (v_isShared_4773_ == 0)
{
lean_ctor_set(v___x_4772_, 4, v___x_4790_);
v___x_4792_ = v___x_4772_;
goto v_reusejp_4791_;
}
else
{
lean_object* v_reuseFailAlloc_4797_; 
v_reuseFailAlloc_4797_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4797_, 0, v_env_4762_);
lean_ctor_set(v_reuseFailAlloc_4797_, 1, v_nextMacroScope_4763_);
lean_ctor_set(v_reuseFailAlloc_4797_, 2, v_ngen_4764_);
lean_ctor_set(v_reuseFailAlloc_4797_, 3, v_auxDeclNGen_4765_);
lean_ctor_set(v_reuseFailAlloc_4797_, 4, v___x_4790_);
lean_ctor_set(v_reuseFailAlloc_4797_, 5, v_cache_4766_);
lean_ctor_set(v_reuseFailAlloc_4797_, 6, v_recordedDeps_4767_);
lean_ctor_set(v_reuseFailAlloc_4797_, 7, v_messages_4768_);
lean_ctor_set(v_reuseFailAlloc_4797_, 8, v_infoState_4769_);
lean_ctor_set(v_reuseFailAlloc_4797_, 9, v_snapshotTasks_4770_);
v___x_4792_ = v_reuseFailAlloc_4797_;
goto v_reusejp_4791_;
}
v_reusejp_4791_:
{
lean_object* v___x_4793_; lean_object* v___x_4795_; 
v___x_4793_ = lean_st_ref_put(v___y_4752_, v___x_4792_);
if (v_isShared_4759_ == 0)
{
lean_ctor_set(v___x_4758_, 0, v___x_4779_);
v___x_4795_ = v___x_4758_;
goto v_reusejp_4794_;
}
else
{
lean_object* v_reuseFailAlloc_4796_; 
v_reuseFailAlloc_4796_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4796_, 0, v___x_4779_);
v___x_4795_ = v_reuseFailAlloc_4796_;
goto v_reusejp_4794_;
}
v_reusejp_4794_:
{
return v___x_4795_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___boxed(lean_object* v_cls_4802_, lean_object* v_msg_4803_, lean_object* v___y_4804_, lean_object* v___y_4805_, lean_object* v___y_4806_, lean_object* v___y_4807_, lean_object* v___y_4808_){
_start:
{
lean_object* v_res_4809_; 
v_res_4809_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg(v_cls_4802_, v_msg_4803_, v___y_4804_, v___y_4805_, v___y_4806_, v___y_4807_);
lean_dec(v___y_4807_);
lean_dec_ref(v___y_4806_);
lean_dec(v___y_4805_);
lean_dec_ref(v___y_4804_);
return v_res_4809_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1(uint8_t v___x_4810_, lean_object* v___f_4811_, lean_object* v_____r_4812_, lean_object* v___y_4813_, lean_object* v___y_4814_, lean_object* v___y_4815_, lean_object* v___y_4816_, lean_object* v___y_4817_, lean_object* v___y_4818_, lean_object* v___y_4819_, lean_object* v___y_4820_, lean_object* v___y_4821_, lean_object* v___y_4822_, lean_object* v___y_4823_, lean_object* v___y_4824_){
_start:
{
lean_object* v___x_4826_; lean_object* v_caches_4827_; lean_object* v_typeAnalysis_4828_; lean_object* v_target_4829_; lean_object* v_hypotheses_4830_; lean_object* v_eprBvProblem_4831_; lean_object* v___x_4833_; uint8_t v_isShared_4834_; uint8_t v_isSharedCheck_4841_; 
v___x_4826_ = lean_st_ref_take(v___y_4815_);
v_caches_4827_ = lean_ctor_get(v___x_4826_, 0);
v_typeAnalysis_4828_ = lean_ctor_get(v___x_4826_, 1);
v_target_4829_ = lean_ctor_get(v___x_4826_, 2);
v_hypotheses_4830_ = lean_ctor_get(v___x_4826_, 3);
v_eprBvProblem_4831_ = lean_ctor_get(v___x_4826_, 4);
v_isSharedCheck_4841_ = !lean_is_exclusive(v___x_4826_);
if (v_isSharedCheck_4841_ == 0)
{
v___x_4833_ = v___x_4826_;
v_isShared_4834_ = v_isSharedCheck_4841_;
goto v_resetjp_4832_;
}
else
{
lean_inc(v_eprBvProblem_4831_);
lean_inc(v_hypotheses_4830_);
lean_inc(v_target_4829_);
lean_inc(v_typeAnalysis_4828_);
lean_inc(v_caches_4827_);
lean_dec(v___x_4826_);
v___x_4833_ = lean_box(0);
v_isShared_4834_ = v_isSharedCheck_4841_;
goto v_resetjp_4832_;
}
v_resetjp_4832_:
{
lean_object* v___x_4835_; lean_object* v___x_4837_; 
v___x_4835_ = lean_box(0);
if (v_isShared_4834_ == 0)
{
v___x_4837_ = v___x_4833_;
goto v_reusejp_4836_;
}
else
{
lean_object* v_reuseFailAlloc_4840_; 
v_reuseFailAlloc_4840_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_4840_, 0, v_caches_4827_);
lean_ctor_set(v_reuseFailAlloc_4840_, 1, v_typeAnalysis_4828_);
lean_ctor_set(v_reuseFailAlloc_4840_, 2, v_target_4829_);
lean_ctor_set(v_reuseFailAlloc_4840_, 3, v_hypotheses_4830_);
lean_ctor_set(v_reuseFailAlloc_4840_, 4, v_eprBvProblem_4831_);
v___x_4837_ = v_reuseFailAlloc_4840_;
goto v_reusejp_4836_;
}
v_reusejp_4836_:
{
lean_object* v___x_4838_; lean_object* v___x_4839_; 
lean_ctor_set_uint8(v___x_4837_, sizeof(void*)*5, v___x_4810_);
v___x_4838_ = lean_st_ref_put(v___y_4815_, v___x_4837_);
lean_inc(v___y_4824_);
lean_inc_ref(v___y_4823_);
lean_inc(v___y_4822_);
lean_inc_ref(v___y_4821_);
lean_inc(v___y_4820_);
lean_inc_ref(v___y_4819_);
lean_inc(v___y_4818_);
lean_inc_ref(v___y_4817_);
lean_inc(v___y_4816_);
lean_inc(v___y_4815_);
lean_inc_ref(v___y_4814_);
lean_inc(v___y_4813_);
v___x_4839_ = lean_apply_14(v___f_4811_, v___x_4835_, v___y_4813_, v___y_4814_, v___y_4815_, v___y_4816_, v___y_4817_, v___y_4818_, v___y_4819_, v___y_4820_, v___y_4821_, v___y_4822_, v___y_4823_, v___y_4824_, lean_box(0));
return v___x_4839_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1___boxed(lean_object* v___x_4842_, lean_object* v___f_4843_, lean_object* v_____r_4844_, lean_object* v___y_4845_, lean_object* v___y_4846_, lean_object* v___y_4847_, lean_object* v___y_4848_, lean_object* v___y_4849_, lean_object* v___y_4850_, lean_object* v___y_4851_, lean_object* v___y_4852_, lean_object* v___y_4853_, lean_object* v___y_4854_, lean_object* v___y_4855_, lean_object* v___y_4856_, lean_object* v___y_4857_){
_start:
{
uint8_t v___x_35907__boxed_4858_; lean_object* v_res_4859_; 
v___x_35907__boxed_4858_ = lean_unbox(v___x_4842_);
v_res_4859_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1(v___x_35907__boxed_4858_, v___f_4843_, v_____r_4844_, v___y_4845_, v___y_4846_, v___y_4847_, v___y_4848_, v___y_4849_, v___y_4850_, v___y_4851_, v___y_4852_, v___y_4853_, v___y_4854_, v___y_4855_, v___y_4856_);
lean_dec(v___y_4856_);
lean_dec_ref(v___y_4855_);
lean_dec(v___y_4854_);
lean_dec_ref(v___y_4853_);
lean_dec(v___y_4852_);
lean_dec_ref(v___y_4851_);
lean_dec(v___y_4850_);
lean_dec_ref(v___y_4849_);
lean_dec(v___y_4848_);
lean_dec(v___y_4847_);
lean_dec_ref(v___y_4846_);
lean_dec(v___y_4845_);
return v_res_4859_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0(lean_object* v_snd_4860_, lean_object* v_a_4861_, lean_object* v___x_4862_, lean_object* v_____r_4863_, lean_object* v___y_4864_, lean_object* v___y_4865_, lean_object* v___y_4866_, lean_object* v___y_4867_, lean_object* v___y_4868_, lean_object* v___y_4869_, lean_object* v___y_4870_, lean_object* v___y_4871_, lean_object* v___y_4872_, lean_object* v___y_4873_, lean_object* v___y_4874_, lean_object* v___y_4875_){
_start:
{
lean_object* v___x_4877_; lean_object* v___x_4878_; lean_object* v___x_4879_; lean_object* v___x_4880_; 
v___x_4877_ = lean_array_push(v_snd_4860_, v_a_4861_);
v___x_4878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4878_, 0, v___x_4862_);
lean_ctor_set(v___x_4878_, 1, v___x_4877_);
v___x_4879_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4879_, 0, v___x_4878_);
v___x_4880_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4880_, 0, v___x_4879_);
return v___x_4880_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_snd_4881_ = _args[0];
lean_object* v_a_4882_ = _args[1];
lean_object* v___x_4883_ = _args[2];
lean_object* v_____r_4884_ = _args[3];
lean_object* v___y_4885_ = _args[4];
lean_object* v___y_4886_ = _args[5];
lean_object* v___y_4887_ = _args[6];
lean_object* v___y_4888_ = _args[7];
lean_object* v___y_4889_ = _args[8];
lean_object* v___y_4890_ = _args[9];
lean_object* v___y_4891_ = _args[10];
lean_object* v___y_4892_ = _args[11];
lean_object* v___y_4893_ = _args[12];
lean_object* v___y_4894_ = _args[13];
lean_object* v___y_4895_ = _args[14];
lean_object* v___y_4896_ = _args[15];
lean_object* v___y_4897_ = _args[16];
_start:
{
lean_object* v_res_4898_; 
v_res_4898_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0(v_snd_4881_, v_a_4882_, v___x_4883_, v_____r_4884_, v___y_4885_, v___y_4886_, v___y_4887_, v___y_4888_, v___y_4889_, v___y_4890_, v___y_4891_, v___y_4892_, v___y_4893_, v___y_4894_, v___y_4895_, v___y_4896_);
lean_dec(v___y_4896_);
lean_dec_ref(v___y_4895_);
lean_dec(v___y_4894_);
lean_dec_ref(v___y_4893_);
lean_dec(v___y_4892_);
lean_dec_ref(v___y_4891_);
lean_dec(v___y_4890_);
lean_dec_ref(v___y_4889_);
lean_dec(v___y_4888_);
lean_dec(v___y_4887_);
lean_dec_ref(v___y_4886_);
lean_dec(v___y_4885_);
return v_res_4898_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg(lean_object* v_upperBound_4899_, lean_object* v___x_4900_, lean_object* v_methods_4901_, lean_object* v_config_4902_, lean_object* v_a_4903_, lean_object* v_b_4904_, lean_object* v___y_4905_, lean_object* v___y_4906_, lean_object* v___y_4907_, lean_object* v___y_4908_, lean_object* v___y_4909_, lean_object* v___y_4910_, lean_object* v___y_4911_, lean_object* v___y_4912_, lean_object* v___y_4913_, lean_object* v___y_4914_, lean_object* v___y_4915_, lean_object* v___y_4916_){
_start:
{
lean_object* v___y_4919_; uint8_t v___x_4941_; 
v___x_4941_ = lean_nat_dec_lt(v_a_4903_, v_upperBound_4899_);
if (v___x_4941_ == 0)
{
lean_object* v___x_4942_; 
lean_dec(v_a_4903_);
lean_dec_ref(v_config_4902_);
lean_dec_ref(v_methods_4901_);
v___x_4942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4942_, 0, v_b_4904_);
return v___x_4942_;
}
else
{
lean_object* v_snd_4943_; lean_object* v___x_4945_; uint8_t v_isShared_4946_; uint8_t v_isSharedCheck_5041_; 
v_snd_4943_ = lean_ctor_get(v_b_4904_, 1);
v_isSharedCheck_5041_ = !lean_is_exclusive(v_b_4904_);
if (v_isSharedCheck_5041_ == 0)
{
lean_object* v_unused_5042_; 
v_unused_5042_ = lean_ctor_get(v_b_4904_, 0);
lean_dec(v_unused_5042_);
v___x_4945_ = v_b_4904_;
v_isShared_4946_ = v_isSharedCheck_5041_;
goto v_resetjp_4944_;
}
else
{
lean_inc(v_snd_4943_);
lean_dec(v_b_4904_);
v___x_4945_ = lean_box(0);
v_isShared_4946_ = v_isSharedCheck_5041_;
goto v_resetjp_4944_;
}
v_resetjp_4944_:
{
lean_object* v___x_4947_; lean_object* v___x_4948_; lean_object* v___x_4949_; lean_object* v___x_4950_; lean_object* v___x_4951_; lean_object* v_type_4952_; lean_object* v___x_4953_; lean_object* v___x_4954_; lean_object* v___x_4955_; lean_object* v___x_4956_; 
v___x_4947_ = lean_box(0);
v___x_4948_ = lean_array_fget_borrowed(v___x_4900_, v_a_4903_);
v___x_4949_ = lean_st_ref_take(v___y_4905_);
v___x_4950_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0);
v___x_4951_ = lean_st_ref_put(v___y_4905_, v___x_4950_);
v_type_4952_ = lean_ctor_get(v___x_4948_, 1);
v___x_4953_ = lean_unsigned_to_nat(0u);
v___x_4954_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4954_, 0, v___x_4953_);
lean_ctor_set(v___x_4954_, 1, v___x_4949_);
lean_ctor_set(v___x_4954_, 2, v___x_4950_);
lean_ctor_set(v___x_4954_, 3, v___x_4950_);
lean_inc_ref(v_type_4952_);
v___x_4955_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_4955_, 0, v_type_4952_);
lean_inc_ref(v_config_4902_);
lean_inc_ref(v_methods_4901_);
v___x_4956_ = l_Lean_Meta_Sym_Simp_SimpM_run___redArg(v___x_4955_, v_methods_4901_, v_config_4902_, v___x_4954_, v___y_4911_, v___y_4912_, v___y_4913_, v___y_4914_, v___y_4915_, v___y_4916_);
if (lean_obj_tag(v___x_4956_) == 0)
{
lean_object* v_a_4957_; lean_object* v_snd_4958_; lean_object* v_fst_4959_; lean_object* v___x_4961_; uint8_t v_isShared_4962_; uint8_t v_isSharedCheck_5032_; 
v_a_4957_ = lean_ctor_get(v___x_4956_, 0);
lean_inc(v_a_4957_);
lean_dec_ref_known(v___x_4956_, 1);
v_snd_4958_ = lean_ctor_get(v_a_4957_, 1);
v_fst_4959_ = lean_ctor_get(v_a_4957_, 0);
v_isSharedCheck_5032_ = !lean_is_exclusive(v_a_4957_);
if (v_isSharedCheck_5032_ == 0)
{
v___x_4961_ = v_a_4957_;
v_isShared_4962_ = v_isSharedCheck_5032_;
goto v_resetjp_4960_;
}
else
{
lean_inc(v_snd_4958_);
lean_inc(v_fst_4959_);
lean_dec(v_a_4957_);
v___x_4961_ = lean_box(0);
v_isShared_4962_ = v_isSharedCheck_5032_;
goto v_resetjp_4960_;
}
v_resetjp_4960_:
{
lean_object* v_persistentCache_4963_; lean_object* v___x_4964_; lean_object* v___x_4965_; 
v_persistentCache_4963_ = lean_ctor_get(v_snd_4958_, 1);
lean_inc_ref(v_persistentCache_4963_);
lean_dec(v_snd_4958_);
v___x_4964_ = lean_st_ref_swap(v___y_4905_, v_persistentCache_4963_);
lean_dec(v___x_4964_);
lean_inc(v___x_4948_);
v___x_4965_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applySimpResult___redArg(v___x_4948_, v_fst_4959_, v___y_4912_, v___y_4913_, v___y_4914_, v___y_4915_, v___y_4916_);
if (lean_obj_tag(v___x_4965_) == 0)
{
lean_object* v_a_4966_; lean_object* v_type_4967_; lean_object* v_value_4968_; uint8_t v___x_4969_; 
v_a_4966_ = lean_ctor_get(v___x_4965_, 0);
lean_inc(v_a_4966_);
lean_dec_ref_known(v___x_4965_, 1);
v_type_4967_ = lean_ctor_get(v_a_4966_, 1);
v_value_4968_ = lean_ctor_get(v_a_4966_, 2);
v___x_4969_ = l_Lean_Expr_isFalse(v_type_4967_);
if (v___x_4969_ == 0)
{
lean_object* v___f_4970_; uint8_t v___x_4971_; 
lean_del_object(v___x_4961_);
lean_inc(v_a_4966_);
lean_inc(v_snd_4943_);
v___f_4970_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0___boxed), 17, 3);
lean_closure_set(v___f_4970_, 0, v_snd_4943_);
lean_closure_set(v___f_4970_, 1, v_a_4966_);
lean_closure_set(v___f_4970_, 2, v___x_4947_);
v___x_4971_ = lean_expr_eqv(v_type_4952_, v_type_4967_);
if (v___x_4971_ == 0)
{
lean_object* v_toCold_4972_; lean_object* v_options_4973_; lean_object* v_inheritedTraceOptions_4974_; uint8_t v_hasTrace_4975_; 
lean_inc_ref(v_type_4967_);
lean_dec(v_a_4966_);
lean_dec(v_snd_4943_);
v_toCold_4972_ = lean_ctor_get(v___y_4915_, 0);
v_options_4973_ = lean_ctor_get(v_toCold_4972_, 2);
v_inheritedTraceOptions_4974_ = lean_ctor_get(v_toCold_4972_, 11);
v_hasTrace_4975_ = lean_ctor_get_uint8(v_options_4973_, sizeof(void*)*1);
if (v_hasTrace_4975_ == 0)
{
lean_dec_ref(v_type_4967_);
lean_del_object(v___x_4945_);
goto v___jp_4976_;
}
else
{
lean_object* v___x_4979_; lean_object* v___x_4980_; uint8_t v___x_4981_; 
v___x_4979_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_4980_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_4981_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4974_, v_options_4973_, v___x_4980_);
if (v___x_4981_ == 0)
{
lean_dec_ref(v_type_4967_);
lean_del_object(v___x_4945_);
goto v___jp_4976_;
}
else
{
lean_object* v___x_4982_; lean_object* v___x_4983_; lean_object* v___x_4985_; 
lean_inc_ref(v_type_4952_);
v___x_4982_ = l_Lean_MessageData_ofExpr(v_type_4952_);
v___x_4983_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1);
if (v_isShared_4946_ == 0)
{
lean_ctor_set_tag(v___x_4945_, 7);
lean_ctor_set(v___x_4945_, 1, v___x_4983_);
lean_ctor_set(v___x_4945_, 0, v___x_4982_);
v___x_4985_ = v___x_4945_;
goto v_reusejp_4984_;
}
else
{
lean_object* v_reuseFailAlloc_4999_; 
v_reuseFailAlloc_4999_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4999_, 0, v___x_4982_);
lean_ctor_set(v_reuseFailAlloc_4999_, 1, v___x_4983_);
v___x_4985_ = v_reuseFailAlloc_4999_;
goto v_reusejp_4984_;
}
v_reusejp_4984_:
{
lean_object* v___x_4986_; lean_object* v___x_4987_; lean_object* v___x_4988_; 
v___x_4986_ = l_Lean_MessageData_ofExpr(v_type_4967_);
v___x_4987_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4987_, 0, v___x_4985_);
lean_ctor_set(v___x_4987_, 1, v___x_4986_);
v___x_4988_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg(v___x_4979_, v___x_4987_, v___y_4913_, v___y_4914_, v___y_4915_, v___y_4916_);
if (lean_obj_tag(v___x_4988_) == 0)
{
lean_object* v_a_4989_; lean_object* v___x_4990_; 
v_a_4989_ = lean_ctor_get(v___x_4988_, 0);
lean_inc(v_a_4989_);
lean_dec_ref_known(v___x_4988_, 1);
v___x_4990_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1(v___x_4941_, v___f_4970_, v_a_4989_, v___y_4905_, v___y_4906_, v___y_4907_, v___y_4908_, v___y_4909_, v___y_4910_, v___y_4911_, v___y_4912_, v___y_4913_, v___y_4914_, v___y_4915_, v___y_4916_);
v___y_4919_ = v___x_4990_;
goto v___jp_4918_;
}
else
{
lean_object* v_a_4991_; lean_object* v___x_4993_; uint8_t v_isShared_4994_; uint8_t v_isSharedCheck_4998_; 
lean_dec_ref(v___f_4970_);
lean_dec(v_a_4903_);
lean_dec_ref(v_config_4902_);
lean_dec_ref(v_methods_4901_);
v_a_4991_ = lean_ctor_get(v___x_4988_, 0);
v_isSharedCheck_4998_ = !lean_is_exclusive(v___x_4988_);
if (v_isSharedCheck_4998_ == 0)
{
v___x_4993_ = v___x_4988_;
v_isShared_4994_ = v_isSharedCheck_4998_;
goto v_resetjp_4992_;
}
else
{
lean_inc(v_a_4991_);
lean_dec(v___x_4988_);
v___x_4993_ = lean_box(0);
v_isShared_4994_ = v_isSharedCheck_4998_;
goto v_resetjp_4992_;
}
v_resetjp_4992_:
{
lean_object* v___x_4996_; 
if (v_isShared_4994_ == 0)
{
v___x_4996_ = v___x_4993_;
goto v_reusejp_4995_;
}
else
{
lean_object* v_reuseFailAlloc_4997_; 
v_reuseFailAlloc_4997_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4997_, 0, v_a_4991_);
v___x_4996_ = v_reuseFailAlloc_4997_;
goto v_reusejp_4995_;
}
v_reusejp_4995_:
{
return v___x_4996_;
}
}
}
}
}
}
v___jp_4976_:
{
lean_object* v___x_4977_; lean_object* v___x_4978_; 
v___x_4977_ = lean_box(0);
v___x_4978_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1(v___x_4941_, v___f_4970_, v___x_4977_, v___y_4905_, v___y_4906_, v___y_4907_, v___y_4908_, v___y_4909_, v___y_4910_, v___y_4911_, v___y_4912_, v___y_4913_, v___y_4914_, v___y_4915_, v___y_4916_);
v___y_4919_ = v___x_4978_;
goto v___jp_4918_;
}
}
else
{
lean_object* v___x_5000_; lean_object* v___x_5001_; 
lean_dec_ref(v___f_4970_);
lean_del_object(v___x_4945_);
v___x_5000_ = lean_box(0);
v___x_5001_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0(v_snd_4943_, v_a_4966_, v___x_4947_, v___x_5000_, v___y_4905_, v___y_4906_, v___y_4907_, v___y_4908_, v___y_4909_, v___y_4910_, v___y_4911_, v___y_4912_, v___y_4913_, v___y_4914_, v___y_4915_, v___y_4916_);
v___y_4919_ = v___x_5001_;
goto v___jp_4918_;
}
}
else
{
lean_object* v___x_5002_; 
lean_inc_ref(v_value_4968_);
lean_dec(v_a_4966_);
lean_del_object(v___x_4945_);
lean_dec(v_a_4903_);
lean_dec_ref(v_config_4902_);
lean_dec_ref(v_methods_4901_);
v___x_5002_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(v_value_4968_, v___y_4907_, v___y_4908_, v___y_4909_, v___y_4910_, v___y_4911_, v___y_4912_, v___y_4913_, v___y_4914_, v___y_4915_, v___y_4916_);
if (lean_obj_tag(v___x_5002_) == 0)
{
lean_object* v___x_5004_; uint8_t v_isShared_5005_; uint8_t v_isSharedCheck_5014_; 
v_isSharedCheck_5014_ = !lean_is_exclusive(v___x_5002_);
if (v_isSharedCheck_5014_ == 0)
{
lean_object* v_unused_5015_; 
v_unused_5015_ = lean_ctor_get(v___x_5002_, 0);
lean_dec(v_unused_5015_);
v___x_5004_ = v___x_5002_;
v_isShared_5005_ = v_isSharedCheck_5014_;
goto v_resetjp_5003_;
}
else
{
lean_dec(v___x_5002_);
v___x_5004_ = lean_box(0);
v_isShared_5005_ = v_isSharedCheck_5014_;
goto v_resetjp_5003_;
}
v_resetjp_5003_:
{
lean_object* v___x_5006_; lean_object* v___x_5007_; lean_object* v___x_5009_; 
v___x_5006_ = lean_box(v___x_4941_);
v___x_5007_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5007_, 0, v___x_5006_);
if (v_isShared_4962_ == 0)
{
lean_ctor_set(v___x_4961_, 1, v_snd_4943_);
lean_ctor_set(v___x_4961_, 0, v___x_5007_);
v___x_5009_ = v___x_4961_;
goto v_reusejp_5008_;
}
else
{
lean_object* v_reuseFailAlloc_5013_; 
v_reuseFailAlloc_5013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5013_, 0, v___x_5007_);
lean_ctor_set(v_reuseFailAlloc_5013_, 1, v_snd_4943_);
v___x_5009_ = v_reuseFailAlloc_5013_;
goto v_reusejp_5008_;
}
v_reusejp_5008_:
{
lean_object* v___x_5011_; 
if (v_isShared_5005_ == 0)
{
lean_ctor_set(v___x_5004_, 0, v___x_5009_);
v___x_5011_ = v___x_5004_;
goto v_reusejp_5010_;
}
else
{
lean_object* v_reuseFailAlloc_5012_; 
v_reuseFailAlloc_5012_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5012_, 0, v___x_5009_);
v___x_5011_ = v_reuseFailAlloc_5012_;
goto v_reusejp_5010_;
}
v_reusejp_5010_:
{
return v___x_5011_;
}
}
}
}
else
{
lean_object* v_a_5016_; lean_object* v___x_5018_; uint8_t v_isShared_5019_; uint8_t v_isSharedCheck_5023_; 
lean_del_object(v___x_4961_);
lean_dec(v_snd_4943_);
v_a_5016_ = lean_ctor_get(v___x_5002_, 0);
v_isSharedCheck_5023_ = !lean_is_exclusive(v___x_5002_);
if (v_isSharedCheck_5023_ == 0)
{
v___x_5018_ = v___x_5002_;
v_isShared_5019_ = v_isSharedCheck_5023_;
goto v_resetjp_5017_;
}
else
{
lean_inc(v_a_5016_);
lean_dec(v___x_5002_);
v___x_5018_ = lean_box(0);
v_isShared_5019_ = v_isSharedCheck_5023_;
goto v_resetjp_5017_;
}
v_resetjp_5017_:
{
lean_object* v___x_5021_; 
if (v_isShared_5019_ == 0)
{
v___x_5021_ = v___x_5018_;
goto v_reusejp_5020_;
}
else
{
lean_object* v_reuseFailAlloc_5022_; 
v_reuseFailAlloc_5022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5022_, 0, v_a_5016_);
v___x_5021_ = v_reuseFailAlloc_5022_;
goto v_reusejp_5020_;
}
v_reusejp_5020_:
{
return v___x_5021_;
}
}
}
}
}
else
{
lean_object* v_a_5024_; lean_object* v___x_5026_; uint8_t v_isShared_5027_; uint8_t v_isSharedCheck_5031_; 
lean_del_object(v___x_4961_);
lean_del_object(v___x_4945_);
lean_dec(v_snd_4943_);
lean_dec(v_a_4903_);
lean_dec_ref(v_config_4902_);
lean_dec_ref(v_methods_4901_);
v_a_5024_ = lean_ctor_get(v___x_4965_, 0);
v_isSharedCheck_5031_ = !lean_is_exclusive(v___x_4965_);
if (v_isSharedCheck_5031_ == 0)
{
v___x_5026_ = v___x_4965_;
v_isShared_5027_ = v_isSharedCheck_5031_;
goto v_resetjp_5025_;
}
else
{
lean_inc(v_a_5024_);
lean_dec(v___x_4965_);
v___x_5026_ = lean_box(0);
v_isShared_5027_ = v_isSharedCheck_5031_;
goto v_resetjp_5025_;
}
v_resetjp_5025_:
{
lean_object* v___x_5029_; 
if (v_isShared_5027_ == 0)
{
v___x_5029_ = v___x_5026_;
goto v_reusejp_5028_;
}
else
{
lean_object* v_reuseFailAlloc_5030_; 
v_reuseFailAlloc_5030_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5030_, 0, v_a_5024_);
v___x_5029_ = v_reuseFailAlloc_5030_;
goto v_reusejp_5028_;
}
v_reusejp_5028_:
{
return v___x_5029_;
}
}
}
}
}
else
{
lean_object* v_a_5033_; lean_object* v___x_5035_; uint8_t v_isShared_5036_; uint8_t v_isSharedCheck_5040_; 
lean_del_object(v___x_4945_);
lean_dec(v_snd_4943_);
lean_dec(v_a_4903_);
lean_dec_ref(v_config_4902_);
lean_dec_ref(v_methods_4901_);
v_a_5033_ = lean_ctor_get(v___x_4956_, 0);
v_isSharedCheck_5040_ = !lean_is_exclusive(v___x_4956_);
if (v_isSharedCheck_5040_ == 0)
{
v___x_5035_ = v___x_4956_;
v_isShared_5036_ = v_isSharedCheck_5040_;
goto v_resetjp_5034_;
}
else
{
lean_inc(v_a_5033_);
lean_dec(v___x_4956_);
v___x_5035_ = lean_box(0);
v_isShared_5036_ = v_isSharedCheck_5040_;
goto v_resetjp_5034_;
}
v_resetjp_5034_:
{
lean_object* v___x_5038_; 
if (v_isShared_5036_ == 0)
{
v___x_5038_ = v___x_5035_;
goto v_reusejp_5037_;
}
else
{
lean_object* v_reuseFailAlloc_5039_; 
v_reuseFailAlloc_5039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5039_, 0, v_a_5033_);
v___x_5038_ = v_reuseFailAlloc_5039_;
goto v_reusejp_5037_;
}
v_reusejp_5037_:
{
return v___x_5038_;
}
}
}
}
}
v___jp_4918_:
{
if (lean_obj_tag(v___y_4919_) == 0)
{
lean_object* v_a_4920_; lean_object* v___x_4922_; uint8_t v_isShared_4923_; uint8_t v_isSharedCheck_4932_; 
v_a_4920_ = lean_ctor_get(v___y_4919_, 0);
v_isSharedCheck_4932_ = !lean_is_exclusive(v___y_4919_);
if (v_isSharedCheck_4932_ == 0)
{
v___x_4922_ = v___y_4919_;
v_isShared_4923_ = v_isSharedCheck_4932_;
goto v_resetjp_4921_;
}
else
{
lean_inc(v_a_4920_);
lean_dec(v___y_4919_);
v___x_4922_ = lean_box(0);
v_isShared_4923_ = v_isSharedCheck_4932_;
goto v_resetjp_4921_;
}
v_resetjp_4921_:
{
if (lean_obj_tag(v_a_4920_) == 0)
{
lean_object* v_a_4924_; lean_object* v___x_4926_; 
lean_dec(v_a_4903_);
lean_dec_ref(v_config_4902_);
lean_dec_ref(v_methods_4901_);
v_a_4924_ = lean_ctor_get(v_a_4920_, 0);
lean_inc(v_a_4924_);
lean_dec_ref_known(v_a_4920_, 1);
if (v_isShared_4923_ == 0)
{
lean_ctor_set(v___x_4922_, 0, v_a_4924_);
v___x_4926_ = v___x_4922_;
goto v_reusejp_4925_;
}
else
{
lean_object* v_reuseFailAlloc_4927_; 
v_reuseFailAlloc_4927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4927_, 0, v_a_4924_);
v___x_4926_ = v_reuseFailAlloc_4927_;
goto v_reusejp_4925_;
}
v_reusejp_4925_:
{
return v___x_4926_;
}
}
else
{
lean_object* v_a_4928_; lean_object* v___x_4929_; lean_object* v___x_4930_; 
lean_del_object(v___x_4922_);
v_a_4928_ = lean_ctor_get(v_a_4920_, 0);
lean_inc(v_a_4928_);
lean_dec_ref_known(v_a_4920_, 1);
v___x_4929_ = lean_unsigned_to_nat(1u);
v___x_4930_ = lean_nat_add(v_a_4903_, v___x_4929_);
lean_dec(v_a_4903_);
v_a_4903_ = v___x_4930_;
v_b_4904_ = v_a_4928_;
goto _start;
}
}
}
else
{
lean_object* v_a_4933_; lean_object* v___x_4935_; uint8_t v_isShared_4936_; uint8_t v_isSharedCheck_4940_; 
lean_dec(v_a_4903_);
lean_dec_ref(v_config_4902_);
lean_dec_ref(v_methods_4901_);
v_a_4933_ = lean_ctor_get(v___y_4919_, 0);
v_isSharedCheck_4940_ = !lean_is_exclusive(v___y_4919_);
if (v_isSharedCheck_4940_ == 0)
{
v___x_4935_ = v___y_4919_;
v_isShared_4936_ = v_isSharedCheck_4940_;
goto v_resetjp_4934_;
}
else
{
lean_inc(v_a_4933_);
lean_dec(v___y_4919_);
v___x_4935_ = lean_box(0);
v_isShared_4936_ = v_isSharedCheck_4940_;
goto v_resetjp_4934_;
}
v_resetjp_4934_:
{
lean_object* v___x_4938_; 
if (v_isShared_4936_ == 0)
{
v___x_4938_ = v___x_4935_;
goto v_reusejp_4937_;
}
else
{
lean_object* v_reuseFailAlloc_4939_; 
v_reuseFailAlloc_4939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4939_, 0, v_a_4933_);
v___x_4938_ = v_reuseFailAlloc_4939_;
goto v_reusejp_4937_;
}
v_reusejp_4937_:
{
return v___x_4938_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___boxed(lean_object** _args){
lean_object* v_upperBound_5043_ = _args[0];
lean_object* v___x_5044_ = _args[1];
lean_object* v_methods_5045_ = _args[2];
lean_object* v_config_5046_ = _args[3];
lean_object* v_a_5047_ = _args[4];
lean_object* v_b_5048_ = _args[5];
lean_object* v___y_5049_ = _args[6];
lean_object* v___y_5050_ = _args[7];
lean_object* v___y_5051_ = _args[8];
lean_object* v___y_5052_ = _args[9];
lean_object* v___y_5053_ = _args[10];
lean_object* v___y_5054_ = _args[11];
lean_object* v___y_5055_ = _args[12];
lean_object* v___y_5056_ = _args[13];
lean_object* v___y_5057_ = _args[14];
lean_object* v___y_5058_ = _args[15];
lean_object* v___y_5059_ = _args[16];
lean_object* v___y_5060_ = _args[17];
lean_object* v___y_5061_ = _args[18];
_start:
{
lean_object* v_res_5062_; 
v_res_5062_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg(v_upperBound_5043_, v___x_5044_, v_methods_5045_, v_config_5046_, v_a_5047_, v_b_5048_, v___y_5049_, v___y_5050_, v___y_5051_, v___y_5052_, v___y_5053_, v___y_5054_, v___y_5055_, v___y_5056_, v___y_5057_, v___y_5058_, v___y_5059_, v___y_5060_);
lean_dec(v___y_5060_);
lean_dec_ref(v___y_5059_);
lean_dec(v___y_5058_);
lean_dec_ref(v___y_5057_);
lean_dec(v___y_5056_);
lean_dec_ref(v___y_5055_);
lean_dec(v___y_5054_);
lean_dec_ref(v___y_5053_);
lean_dec(v___y_5052_);
lean_dec(v___y_5051_);
lean_dec_ref(v___y_5050_);
lean_dec(v___y_5049_);
lean_dec_ref(v___x_5044_);
lean_dec(v_upperBound_5043_);
return v_res_5062_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go(lean_object* v_methods_5063_, lean_object* v_config_5064_, lean_object* v_a_5065_, lean_object* v_a_5066_, lean_object* v_a_5067_, lean_object* v_a_5068_, lean_object* v_a_5069_, lean_object* v_a_5070_, lean_object* v_a_5071_, lean_object* v_a_5072_, lean_object* v_a_5073_, lean_object* v_a_5074_, lean_object* v_a_5075_, lean_object* v_a_5076_){
_start:
{
lean_object* v___x_5078_; lean_object* v_hypotheses_5079_; lean_object* v___x_5080_; lean_object* v_newHyps_5081_; lean_object* v___x_5082_; lean_object* v___x_5083_; lean_object* v___x_5084_; lean_object* v___x_5085_; 
v___x_5078_ = lean_st_ref_get(v_a_5067_);
v_hypotheses_5079_ = lean_ctor_get(v___x_5078_, 3);
lean_inc_ref(v_hypotheses_5079_);
lean_dec(v___x_5078_);
v___x_5080_ = lean_array_get_size(v_hypotheses_5079_);
v_newHyps_5081_ = lean_mk_empty_array_with_capacity(v___x_5080_);
v___x_5082_ = lean_unsigned_to_nat(0u);
v___x_5083_ = lean_box(0);
v___x_5084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5084_, 0, v___x_5083_);
lean_ctor_set(v___x_5084_, 1, v_newHyps_5081_);
v___x_5085_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg(v___x_5080_, v_hypotheses_5079_, v_methods_5063_, v_config_5064_, v___x_5082_, v___x_5084_, v_a_5065_, v_a_5066_, v_a_5067_, v_a_5068_, v_a_5069_, v_a_5070_, v_a_5071_, v_a_5072_, v_a_5073_, v_a_5074_, v_a_5075_, v_a_5076_);
lean_dec_ref(v_hypotheses_5079_);
if (lean_obj_tag(v___x_5085_) == 0)
{
lean_object* v_a_5086_; lean_object* v___x_5088_; uint8_t v_isShared_5089_; uint8_t v_isSharedCheck_5116_; 
v_a_5086_ = lean_ctor_get(v___x_5085_, 0);
v_isSharedCheck_5116_ = !lean_is_exclusive(v___x_5085_);
if (v_isSharedCheck_5116_ == 0)
{
v___x_5088_ = v___x_5085_;
v_isShared_5089_ = v_isSharedCheck_5116_;
goto v_resetjp_5087_;
}
else
{
lean_inc(v_a_5086_);
lean_dec(v___x_5085_);
v___x_5088_ = lean_box(0);
v_isShared_5089_ = v_isSharedCheck_5116_;
goto v_resetjp_5087_;
}
v_resetjp_5087_:
{
lean_object* v_fst_5090_; 
v_fst_5090_ = lean_ctor_get(v_a_5086_, 0);
if (lean_obj_tag(v_fst_5090_) == 0)
{
lean_object* v_snd_5091_; lean_object* v___x_5092_; lean_object* v_caches_5093_; lean_object* v_typeAnalysis_5094_; lean_object* v_target_5095_; uint8_t v_didChange_5096_; lean_object* v_eprBvProblem_5097_; lean_object* v___x_5099_; uint8_t v_isShared_5100_; uint8_t v_isSharedCheck_5110_; 
v_snd_5091_ = lean_ctor_get(v_a_5086_, 1);
lean_inc(v_snd_5091_);
lean_dec(v_a_5086_);
v___x_5092_ = lean_st_ref_take(v_a_5067_);
v_caches_5093_ = lean_ctor_get(v___x_5092_, 0);
v_typeAnalysis_5094_ = lean_ctor_get(v___x_5092_, 1);
v_target_5095_ = lean_ctor_get(v___x_5092_, 2);
v_didChange_5096_ = lean_ctor_get_uint8(v___x_5092_, sizeof(void*)*5);
v_eprBvProblem_5097_ = lean_ctor_get(v___x_5092_, 4);
v_isSharedCheck_5110_ = !lean_is_exclusive(v___x_5092_);
if (v_isSharedCheck_5110_ == 0)
{
lean_object* v_unused_5111_; 
v_unused_5111_ = lean_ctor_get(v___x_5092_, 3);
lean_dec(v_unused_5111_);
v___x_5099_ = v___x_5092_;
v_isShared_5100_ = v_isSharedCheck_5110_;
goto v_resetjp_5098_;
}
else
{
lean_inc(v_eprBvProblem_5097_);
lean_inc(v_target_5095_);
lean_inc(v_typeAnalysis_5094_);
lean_inc(v_caches_5093_);
lean_dec(v___x_5092_);
v___x_5099_ = lean_box(0);
v_isShared_5100_ = v_isSharedCheck_5110_;
goto v_resetjp_5098_;
}
v_resetjp_5098_:
{
lean_object* v___x_5102_; 
if (v_isShared_5100_ == 0)
{
lean_ctor_set(v___x_5099_, 3, v_snd_5091_);
v___x_5102_ = v___x_5099_;
goto v_reusejp_5101_;
}
else
{
lean_object* v_reuseFailAlloc_5109_; 
v_reuseFailAlloc_5109_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_5109_, 0, v_caches_5093_);
lean_ctor_set(v_reuseFailAlloc_5109_, 1, v_typeAnalysis_5094_);
lean_ctor_set(v_reuseFailAlloc_5109_, 2, v_target_5095_);
lean_ctor_set(v_reuseFailAlloc_5109_, 3, v_snd_5091_);
lean_ctor_set(v_reuseFailAlloc_5109_, 4, v_eprBvProblem_5097_);
lean_ctor_set_uint8(v_reuseFailAlloc_5109_, sizeof(void*)*5, v_didChange_5096_);
v___x_5102_ = v_reuseFailAlloc_5109_;
goto v_reusejp_5101_;
}
v_reusejp_5101_:
{
lean_object* v___x_5103_; uint8_t v___x_5104_; lean_object* v___x_5105_; lean_object* v___x_5107_; 
v___x_5103_ = lean_st_ref_put(v_a_5067_, v___x_5102_);
v___x_5104_ = 0;
v___x_5105_ = lean_box(v___x_5104_);
if (v_isShared_5089_ == 0)
{
lean_ctor_set(v___x_5088_, 0, v___x_5105_);
v___x_5107_ = v___x_5088_;
goto v_reusejp_5106_;
}
else
{
lean_object* v_reuseFailAlloc_5108_; 
v_reuseFailAlloc_5108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5108_, 0, v___x_5105_);
v___x_5107_ = v_reuseFailAlloc_5108_;
goto v_reusejp_5106_;
}
v_reusejp_5106_:
{
return v___x_5107_;
}
}
}
}
else
{
lean_object* v_val_5112_; lean_object* v___x_5114_; 
lean_inc_ref(v_fst_5090_);
lean_dec(v_a_5086_);
v_val_5112_ = lean_ctor_get(v_fst_5090_, 0);
lean_inc(v_val_5112_);
lean_dec_ref_known(v_fst_5090_, 1);
if (v_isShared_5089_ == 0)
{
lean_ctor_set(v___x_5088_, 0, v_val_5112_);
v___x_5114_ = v___x_5088_;
goto v_reusejp_5113_;
}
else
{
lean_object* v_reuseFailAlloc_5115_; 
v_reuseFailAlloc_5115_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5115_, 0, v_val_5112_);
v___x_5114_ = v_reuseFailAlloc_5115_;
goto v_reusejp_5113_;
}
v_reusejp_5113_:
{
return v___x_5114_;
}
}
}
}
else
{
lean_object* v_a_5117_; lean_object* v___x_5119_; uint8_t v_isShared_5120_; uint8_t v_isSharedCheck_5124_; 
v_a_5117_ = lean_ctor_get(v___x_5085_, 0);
v_isSharedCheck_5124_ = !lean_is_exclusive(v___x_5085_);
if (v_isSharedCheck_5124_ == 0)
{
v___x_5119_ = v___x_5085_;
v_isShared_5120_ = v_isSharedCheck_5124_;
goto v_resetjp_5118_;
}
else
{
lean_inc(v_a_5117_);
lean_dec(v___x_5085_);
v___x_5119_ = lean_box(0);
v_isShared_5120_ = v_isSharedCheck_5124_;
goto v_resetjp_5118_;
}
v_resetjp_5118_:
{
lean_object* v___x_5122_; 
if (v_isShared_5120_ == 0)
{
v___x_5122_ = v___x_5119_;
goto v_reusejp_5121_;
}
else
{
lean_object* v_reuseFailAlloc_5123_; 
v_reuseFailAlloc_5123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5123_, 0, v_a_5117_);
v___x_5122_ = v_reuseFailAlloc_5123_;
goto v_reusejp_5121_;
}
v_reusejp_5121_:
{
return v___x_5122_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go___boxed(lean_object* v_methods_5125_, lean_object* v_config_5126_, lean_object* v_a_5127_, lean_object* v_a_5128_, lean_object* v_a_5129_, lean_object* v_a_5130_, lean_object* v_a_5131_, lean_object* v_a_5132_, lean_object* v_a_5133_, lean_object* v_a_5134_, lean_object* v_a_5135_, lean_object* v_a_5136_, lean_object* v_a_5137_, lean_object* v_a_5138_, lean_object* v_a_5139_){
_start:
{
lean_object* v_res_5140_; 
v_res_5140_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go(v_methods_5125_, v_config_5126_, v_a_5127_, v_a_5128_, v_a_5129_, v_a_5130_, v_a_5131_, v_a_5132_, v_a_5133_, v_a_5134_, v_a_5135_, v_a_5136_, v_a_5137_, v_a_5138_);
lean_dec(v_a_5138_);
lean_dec_ref(v_a_5137_);
lean_dec(v_a_5136_);
lean_dec_ref(v_a_5135_);
lean_dec(v_a_5134_);
lean_dec_ref(v_a_5133_);
lean_dec(v_a_5132_);
lean_dec_ref(v_a_5131_);
lean_dec(v_a_5130_);
lean_dec(v_a_5129_);
lean_dec_ref(v_a_5128_);
lean_dec(v_a_5127_);
return v_res_5140_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0(lean_object* v_cls_5141_, lean_object* v_msg_5142_, lean_object* v___y_5143_, lean_object* v___y_5144_, lean_object* v___y_5145_, lean_object* v___y_5146_, lean_object* v___y_5147_, lean_object* v___y_5148_, lean_object* v___y_5149_, lean_object* v___y_5150_, lean_object* v___y_5151_, lean_object* v___y_5152_, lean_object* v___y_5153_, lean_object* v___y_5154_){
_start:
{
lean_object* v___x_5156_; 
v___x_5156_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg(v_cls_5141_, v_msg_5142_, v___y_5151_, v___y_5152_, v___y_5153_, v___y_5154_);
return v___x_5156_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___boxed(lean_object* v_cls_5157_, lean_object* v_msg_5158_, lean_object* v___y_5159_, lean_object* v___y_5160_, lean_object* v___y_5161_, lean_object* v___y_5162_, lean_object* v___y_5163_, lean_object* v___y_5164_, lean_object* v___y_5165_, lean_object* v___y_5166_, lean_object* v___y_5167_, lean_object* v___y_5168_, lean_object* v___y_5169_, lean_object* v___y_5170_, lean_object* v___y_5171_){
_start:
{
lean_object* v_res_5172_; 
v_res_5172_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0(v_cls_5157_, v_msg_5158_, v___y_5159_, v___y_5160_, v___y_5161_, v___y_5162_, v___y_5163_, v___y_5164_, v___y_5165_, v___y_5166_, v___y_5167_, v___y_5168_, v___y_5169_, v___y_5170_);
lean_dec(v___y_5170_);
lean_dec_ref(v___y_5169_);
lean_dec(v___y_5168_);
lean_dec_ref(v___y_5167_);
lean_dec(v___y_5166_);
lean_dec_ref(v___y_5165_);
lean_dec(v___y_5164_);
lean_dec_ref(v___y_5163_);
lean_dec(v___y_5162_);
lean_dec(v___y_5161_);
lean_dec_ref(v___y_5160_);
lean_dec(v___y_5159_);
return v_res_5172_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1(lean_object* v_upperBound_5173_, lean_object* v___x_5174_, lean_object* v_methods_5175_, lean_object* v_config_5176_, lean_object* v_inst_5177_, lean_object* v_R_5178_, lean_object* v_a_5179_, lean_object* v_b_5180_, lean_object* v_c_5181_, lean_object* v___y_5182_, lean_object* v___y_5183_, lean_object* v___y_5184_, lean_object* v___y_5185_, lean_object* v___y_5186_, lean_object* v___y_5187_, lean_object* v___y_5188_, lean_object* v___y_5189_, lean_object* v___y_5190_, lean_object* v___y_5191_, lean_object* v___y_5192_, lean_object* v___y_5193_){
_start:
{
lean_object* v___x_5195_; 
v___x_5195_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg(v_upperBound_5173_, v___x_5174_, v_methods_5175_, v_config_5176_, v_a_5179_, v_b_5180_, v___y_5182_, v___y_5183_, v___y_5184_, v___y_5185_, v___y_5186_, v___y_5187_, v___y_5188_, v___y_5189_, v___y_5190_, v___y_5191_, v___y_5192_, v___y_5193_);
return v___x_5195_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___boxed(lean_object** _args){
lean_object* v_upperBound_5196_ = _args[0];
lean_object* v___x_5197_ = _args[1];
lean_object* v_methods_5198_ = _args[2];
lean_object* v_config_5199_ = _args[3];
lean_object* v_inst_5200_ = _args[4];
lean_object* v_R_5201_ = _args[5];
lean_object* v_a_5202_ = _args[6];
lean_object* v_b_5203_ = _args[7];
lean_object* v_c_5204_ = _args[8];
lean_object* v___y_5205_ = _args[9];
lean_object* v___y_5206_ = _args[10];
lean_object* v___y_5207_ = _args[11];
lean_object* v___y_5208_ = _args[12];
lean_object* v___y_5209_ = _args[13];
lean_object* v___y_5210_ = _args[14];
lean_object* v___y_5211_ = _args[15];
lean_object* v___y_5212_ = _args[16];
lean_object* v___y_5213_ = _args[17];
lean_object* v___y_5214_ = _args[18];
lean_object* v___y_5215_ = _args[19];
lean_object* v___y_5216_ = _args[20];
lean_object* v___y_5217_ = _args[21];
_start:
{
lean_object* v_res_5218_; 
v_res_5218_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1(v_upperBound_5196_, v___x_5197_, v_methods_5198_, v_config_5199_, v_inst_5200_, v_R_5201_, v_a_5202_, v_b_5203_, v_c_5204_, v___y_5205_, v___y_5206_, v___y_5207_, v___y_5208_, v___y_5209_, v___y_5210_, v___y_5211_, v___y_5212_, v___y_5213_, v___y_5214_, v___y_5215_, v___y_5216_);
lean_dec(v___y_5216_);
lean_dec_ref(v___y_5215_);
lean_dec(v___y_5214_);
lean_dec_ref(v___y_5213_);
lean_dec(v___y_5212_);
lean_dec_ref(v___y_5211_);
lean_dec(v___y_5210_);
lean_dec_ref(v___y_5209_);
lean_dec(v___y_5208_);
lean_dec(v___y_5207_);
lean_dec_ref(v___y_5206_);
lean_dec(v___y_5205_);
lean_dec_ref(v___x_5197_);
lean_dec(v_upperBound_5196_);
return v_res_5218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps(lean_object* v_methods_5219_, lean_object* v_config_5220_, lean_object* v_a_5221_, lean_object* v_a_5222_, lean_object* v_a_5223_, lean_object* v_a_5224_, lean_object* v_a_5225_, lean_object* v_a_5226_, lean_object* v_a_5227_, lean_object* v_a_5228_, lean_object* v_a_5229_, lean_object* v_a_5230_, lean_object* v_a_5231_){
_start:
{
lean_object* v___x_5233_; lean_object* v___x_5234_; lean_object* v___x_5235_; 
v___x_5233_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg___closed__0);
v___x_5234_ = lean_st_mk_ref(v___x_5233_);
v___x_5235_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go(v_methods_5219_, v_config_5220_, v___x_5234_, v_a_5221_, v_a_5222_, v_a_5223_, v_a_5224_, v_a_5225_, v_a_5226_, v_a_5227_, v_a_5228_, v_a_5229_, v_a_5230_, v_a_5231_);
if (lean_obj_tag(v___x_5235_) == 0)
{
lean_object* v_a_5236_; lean_object* v___x_5238_; uint8_t v_isShared_5239_; uint8_t v_isSharedCheck_5244_; 
v_a_5236_ = lean_ctor_get(v___x_5235_, 0);
v_isSharedCheck_5244_ = !lean_is_exclusive(v___x_5235_);
if (v_isSharedCheck_5244_ == 0)
{
v___x_5238_ = v___x_5235_;
v_isShared_5239_ = v_isSharedCheck_5244_;
goto v_resetjp_5237_;
}
else
{
lean_inc(v_a_5236_);
lean_dec(v___x_5235_);
v___x_5238_ = lean_box(0);
v_isShared_5239_ = v_isSharedCheck_5244_;
goto v_resetjp_5237_;
}
v_resetjp_5237_:
{
lean_object* v___x_5240_; lean_object* v___x_5242_; 
v___x_5240_ = lean_st_ref_get(v___x_5234_);
lean_dec(v___x_5234_);
lean_dec(v___x_5240_);
if (v_isShared_5239_ == 0)
{
v___x_5242_ = v___x_5238_;
goto v_reusejp_5241_;
}
else
{
lean_object* v_reuseFailAlloc_5243_; 
v_reuseFailAlloc_5243_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5243_, 0, v_a_5236_);
v___x_5242_ = v_reuseFailAlloc_5243_;
goto v_reusejp_5241_;
}
v_reusejp_5241_:
{
return v___x_5242_;
}
}
}
else
{
lean_dec(v___x_5234_);
return v___x_5235_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps___boxed(lean_object* v_methods_5245_, lean_object* v_config_5246_, lean_object* v_a_5247_, lean_object* v_a_5248_, lean_object* v_a_5249_, lean_object* v_a_5250_, lean_object* v_a_5251_, lean_object* v_a_5252_, lean_object* v_a_5253_, lean_object* v_a_5254_, lean_object* v_a_5255_, lean_object* v_a_5256_, lean_object* v_a_5257_, lean_object* v_a_5258_){
_start:
{
lean_object* v_res_5259_; 
v_res_5259_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps(v_methods_5245_, v_config_5246_, v_a_5247_, v_a_5248_, v_a_5249_, v_a_5250_, v_a_5251_, v_a_5252_, v_a_5253_, v_a_5254_, v_a_5255_, v_a_5256_, v_a_5257_);
lean_dec(v_a_5257_);
lean_dec_ref(v_a_5256_);
lean_dec(v_a_5255_);
lean_dec_ref(v_a_5254_);
lean_dec(v_a_5253_);
lean_dec_ref(v_a_5252_);
lean_dec(v_a_5251_);
lean_dec_ref(v_a_5250_);
lean_dec(v_a_5249_);
lean_dec(v_a_5248_);
lean_dec_ref(v_a_5247_);
return v_res_5259_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___redArg(lean_object* v_cls_5260_, lean_object* v_msg_5261_, lean_object* v___y_5262_, lean_object* v___y_5263_, lean_object* v___y_5264_, lean_object* v___y_5265_){
_start:
{
lean_object* v_ref_5267_; lean_object* v___x_5268_; lean_object* v_a_5269_; lean_object* v___x_5271_; uint8_t v_isShared_5272_; uint8_t v_isSharedCheck_5314_; 
v_ref_5267_ = lean_ctor_get(v___y_5264_, 2);
v___x_5268_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0(v_msg_5261_, v___y_5262_, v___y_5263_, v___y_5264_, v___y_5265_);
v_a_5269_ = lean_ctor_get(v___x_5268_, 0);
v_isSharedCheck_5314_ = !lean_is_exclusive(v___x_5268_);
if (v_isSharedCheck_5314_ == 0)
{
v___x_5271_ = v___x_5268_;
v_isShared_5272_ = v_isSharedCheck_5314_;
goto v_resetjp_5270_;
}
else
{
lean_inc(v_a_5269_);
lean_dec(v___x_5268_);
v___x_5271_ = lean_box(0);
v_isShared_5272_ = v_isSharedCheck_5314_;
goto v_resetjp_5270_;
}
v_resetjp_5270_:
{
lean_object* v___x_5273_; lean_object* v_traceState_5274_; lean_object* v_env_5275_; lean_object* v_nextMacroScope_5276_; lean_object* v_ngen_5277_; lean_object* v_auxDeclNGen_5278_; lean_object* v_cache_5279_; lean_object* v_recordedDeps_5280_; lean_object* v_messages_5281_; lean_object* v_infoState_5282_; lean_object* v_snapshotTasks_5283_; lean_object* v___x_5285_; uint8_t v_isShared_5286_; uint8_t v_isSharedCheck_5313_; 
v___x_5273_ = lean_st_ref_take(v___y_5265_);
v_traceState_5274_ = lean_ctor_get(v___x_5273_, 4);
v_env_5275_ = lean_ctor_get(v___x_5273_, 0);
v_nextMacroScope_5276_ = lean_ctor_get(v___x_5273_, 1);
v_ngen_5277_ = lean_ctor_get(v___x_5273_, 2);
v_auxDeclNGen_5278_ = lean_ctor_get(v___x_5273_, 3);
v_cache_5279_ = lean_ctor_get(v___x_5273_, 5);
v_recordedDeps_5280_ = lean_ctor_get(v___x_5273_, 6);
v_messages_5281_ = lean_ctor_get(v___x_5273_, 7);
v_infoState_5282_ = lean_ctor_get(v___x_5273_, 8);
v_snapshotTasks_5283_ = lean_ctor_get(v___x_5273_, 9);
v_isSharedCheck_5313_ = !lean_is_exclusive(v___x_5273_);
if (v_isSharedCheck_5313_ == 0)
{
v___x_5285_ = v___x_5273_;
v_isShared_5286_ = v_isSharedCheck_5313_;
goto v_resetjp_5284_;
}
else
{
lean_inc(v_snapshotTasks_5283_);
lean_inc(v_infoState_5282_);
lean_inc(v_messages_5281_);
lean_inc(v_recordedDeps_5280_);
lean_inc(v_cache_5279_);
lean_inc(v_traceState_5274_);
lean_inc(v_auxDeclNGen_5278_);
lean_inc(v_ngen_5277_);
lean_inc(v_nextMacroScope_5276_);
lean_inc(v_env_5275_);
lean_dec(v___x_5273_);
v___x_5285_ = lean_box(0);
v_isShared_5286_ = v_isSharedCheck_5313_;
goto v_resetjp_5284_;
}
v_resetjp_5284_:
{
uint64_t v_tid_5287_; lean_object* v_traces_5288_; lean_object* v___x_5290_; uint8_t v_isShared_5291_; uint8_t v_isSharedCheck_5312_; 
v_tid_5287_ = lean_ctor_get_uint64(v_traceState_5274_, sizeof(void*)*1);
v_traces_5288_ = lean_ctor_get(v_traceState_5274_, 0);
v_isSharedCheck_5312_ = !lean_is_exclusive(v_traceState_5274_);
if (v_isSharedCheck_5312_ == 0)
{
v___x_5290_ = v_traceState_5274_;
v_isShared_5291_ = v_isSharedCheck_5312_;
goto v_resetjp_5289_;
}
else
{
lean_inc(v_traces_5288_);
lean_dec(v_traceState_5274_);
v___x_5290_ = lean_box(0);
v_isShared_5291_ = v_isSharedCheck_5312_;
goto v_resetjp_5289_;
}
v_resetjp_5289_:
{
lean_object* v___x_5292_; lean_object* v___x_5293_; double v___x_5294_; uint8_t v___x_5295_; lean_object* v___x_5296_; lean_object* v___x_5297_; lean_object* v___x_5298_; lean_object* v___x_5299_; lean_object* v___x_5300_; lean_object* v___x_5301_; lean_object* v___x_5303_; 
v___x_5292_ = lean_box(0);
v___x_5293_ = lean_box(0);
v___x_5294_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0);
v___x_5295_ = 0;
v___x_5296_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__1));
v___x_5297_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_5297_, 0, v_cls_5260_);
lean_ctor_set(v___x_5297_, 1, v___x_5293_);
lean_ctor_set(v___x_5297_, 2, v___x_5296_);
lean_ctor_set_float(v___x_5297_, sizeof(void*)*3, v___x_5294_);
lean_ctor_set_float(v___x_5297_, sizeof(void*)*3 + 8, v___x_5294_);
lean_ctor_set_uint8(v___x_5297_, sizeof(void*)*3 + 16, v___x_5295_);
v___x_5298_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__2));
v___x_5299_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_5299_, 0, v___x_5297_);
lean_ctor_set(v___x_5299_, 1, v_a_5269_);
lean_ctor_set(v___x_5299_, 2, v___x_5298_);
lean_inc(v_ref_5267_);
v___x_5300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5300_, 0, v_ref_5267_);
lean_ctor_set(v___x_5300_, 1, v___x_5299_);
v___x_5301_ = l_Lean_PersistentArray_push___redArg(v_traces_5288_, v___x_5300_);
if (v_isShared_5291_ == 0)
{
lean_ctor_set(v___x_5290_, 0, v___x_5301_);
v___x_5303_ = v___x_5290_;
goto v_reusejp_5302_;
}
else
{
lean_object* v_reuseFailAlloc_5311_; 
v_reuseFailAlloc_5311_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5311_, 0, v___x_5301_);
lean_ctor_set_uint64(v_reuseFailAlloc_5311_, sizeof(void*)*1, v_tid_5287_);
v___x_5303_ = v_reuseFailAlloc_5311_;
goto v_reusejp_5302_;
}
v_reusejp_5302_:
{
lean_object* v___x_5305_; 
if (v_isShared_5286_ == 0)
{
lean_ctor_set(v___x_5285_, 4, v___x_5303_);
v___x_5305_ = v___x_5285_;
goto v_reusejp_5304_;
}
else
{
lean_object* v_reuseFailAlloc_5310_; 
v_reuseFailAlloc_5310_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5310_, 0, v_env_5275_);
lean_ctor_set(v_reuseFailAlloc_5310_, 1, v_nextMacroScope_5276_);
lean_ctor_set(v_reuseFailAlloc_5310_, 2, v_ngen_5277_);
lean_ctor_set(v_reuseFailAlloc_5310_, 3, v_auxDeclNGen_5278_);
lean_ctor_set(v_reuseFailAlloc_5310_, 4, v___x_5303_);
lean_ctor_set(v_reuseFailAlloc_5310_, 5, v_cache_5279_);
lean_ctor_set(v_reuseFailAlloc_5310_, 6, v_recordedDeps_5280_);
lean_ctor_set(v_reuseFailAlloc_5310_, 7, v_messages_5281_);
lean_ctor_set(v_reuseFailAlloc_5310_, 8, v_infoState_5282_);
lean_ctor_set(v_reuseFailAlloc_5310_, 9, v_snapshotTasks_5283_);
v___x_5305_ = v_reuseFailAlloc_5310_;
goto v_reusejp_5304_;
}
v_reusejp_5304_:
{
lean_object* v___x_5306_; lean_object* v___x_5308_; 
v___x_5306_ = lean_st_ref_put(v___y_5265_, v___x_5305_);
if (v_isShared_5272_ == 0)
{
lean_ctor_set(v___x_5271_, 0, v___x_5292_);
v___x_5308_ = v___x_5271_;
goto v_reusejp_5307_;
}
else
{
lean_object* v_reuseFailAlloc_5309_; 
v_reuseFailAlloc_5309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5309_, 0, v___x_5292_);
v___x_5308_ = v_reuseFailAlloc_5309_;
goto v_reusejp_5307_;
}
v_reusejp_5307_:
{
return v___x_5308_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___redArg___boxed(lean_object* v_cls_5315_, lean_object* v_msg_5316_, lean_object* v___y_5317_, lean_object* v___y_5318_, lean_object* v___y_5319_, lean_object* v___y_5320_, lean_object* v___y_5321_){
_start:
{
lean_object* v_res_5322_; 
v_res_5322_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___redArg(v_cls_5315_, v_msg_5316_, v___y_5317_, v___y_5318_, v___y_5319_, v___y_5320_);
lean_dec(v___y_5320_);
lean_dec_ref(v___y_5319_);
lean_dec(v___y_5318_);
lean_dec_ref(v___y_5317_);
return v_res_5322_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___redArg(lean_object* v_upperBound_5323_, lean_object* v___x_5324_, lean_object* v_methods_5325_, lean_object* v_config_5326_, lean_object* v_a_5327_, lean_object* v_b_5328_, lean_object* v___y_5329_, lean_object* v___y_5330_, lean_object* v___y_5331_, lean_object* v___y_5332_, lean_object* v___y_5333_, lean_object* v___y_5334_, lean_object* v___y_5335_, lean_object* v___y_5336_, lean_object* v___y_5337_, lean_object* v___y_5338_, lean_object* v___y_5339_, lean_object* v___y_5340_){
_start:
{
lean_object* v___y_5343_; uint8_t v___x_5365_; 
v___x_5365_ = lean_nat_dec_lt(v_a_5327_, v_upperBound_5323_);
if (v___x_5365_ == 0)
{
lean_object* v___x_5366_; 
lean_dec(v_a_5327_);
lean_dec_ref(v_config_5326_);
lean_dec_ref(v_methods_5325_);
v___x_5366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5366_, 0, v_b_5328_);
return v___x_5366_;
}
else
{
lean_object* v_snd_5367_; lean_object* v___x_5369_; uint8_t v_isShared_5370_; uint8_t v_isSharedCheck_5465_; 
v_snd_5367_ = lean_ctor_get(v_b_5328_, 1);
v_isSharedCheck_5465_ = !lean_is_exclusive(v_b_5328_);
if (v_isSharedCheck_5465_ == 0)
{
lean_object* v_unused_5466_; 
v_unused_5466_ = lean_ctor_get(v_b_5328_, 0);
lean_dec(v_unused_5466_);
v___x_5369_ = v_b_5328_;
v_isShared_5370_ = v_isSharedCheck_5465_;
goto v_resetjp_5368_;
}
else
{
lean_inc(v_snd_5367_);
lean_dec(v_b_5328_);
v___x_5369_ = lean_box(0);
v_isShared_5370_ = v_isSharedCheck_5465_;
goto v_resetjp_5368_;
}
v_resetjp_5368_:
{
lean_object* v___x_5371_; lean_object* v___x_5372_; lean_object* v___x_5373_; lean_object* v___x_5374_; lean_object* v___x_5375_; lean_object* v_type_5376_; lean_object* v___x_5377_; lean_object* v___x_5378_; lean_object* v___x_5379_; lean_object* v___x_5380_; 
v___x_5371_ = lean_box(0);
v___x_5372_ = lean_array_fget_borrowed(v___x_5324_, v_a_5327_);
v___x_5373_ = lean_st_ref_take(v___y_5329_);
v___x_5374_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1);
v___x_5375_ = lean_st_ref_put(v___y_5329_, v___x_5374_);
v_type_5376_ = lean_ctor_get(v___x_5372_, 1);
v___x_5377_ = lean_unsigned_to_nat(0u);
v___x_5378_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5378_, 0, v___x_5377_);
lean_ctor_set(v___x_5378_, 1, v___x_5373_);
lean_ctor_set(v___x_5378_, 2, v___x_5374_);
lean_inc_ref(v_type_5376_);
v___x_5379_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_DSimp_dsimp___boxed), 11, 1);
lean_closure_set(v___x_5379_, 0, v_type_5376_);
lean_inc_ref(v_config_5326_);
lean_inc_ref(v_methods_5325_);
v___x_5380_ = l_Lean_Meta_Sym_DSimp_DSimpM_run___redArg(v___x_5379_, v_methods_5325_, v_config_5326_, v___x_5378_, v___y_5335_, v___y_5336_, v___y_5337_, v___y_5338_, v___y_5339_, v___y_5340_);
if (lean_obj_tag(v___x_5380_) == 0)
{
lean_object* v_a_5381_; lean_object* v_snd_5382_; lean_object* v_fst_5383_; lean_object* v___x_5385_; uint8_t v_isShared_5386_; uint8_t v_isSharedCheck_5456_; 
v_a_5381_ = lean_ctor_get(v___x_5380_, 0);
lean_inc(v_a_5381_);
lean_dec_ref_known(v___x_5380_, 1);
v_snd_5382_ = lean_ctor_get(v_a_5381_, 1);
v_fst_5383_ = lean_ctor_get(v_a_5381_, 0);
v_isSharedCheck_5456_ = !lean_is_exclusive(v_a_5381_);
if (v_isSharedCheck_5456_ == 0)
{
v___x_5385_ = v_a_5381_;
v_isShared_5386_ = v_isSharedCheck_5456_;
goto v_resetjp_5384_;
}
else
{
lean_inc(v_snd_5382_);
lean_inc(v_fst_5383_);
lean_dec(v_a_5381_);
v___x_5385_ = lean_box(0);
v_isShared_5386_ = v_isSharedCheck_5456_;
goto v_resetjp_5384_;
}
v_resetjp_5384_:
{
lean_object* v_cache_5387_; lean_object* v___x_5388_; lean_object* v___x_5389_; 
v_cache_5387_ = lean_ctor_get(v_snd_5382_, 1);
lean_inc_ref(v_cache_5387_);
lean_dec(v_snd_5382_);
v___x_5388_ = lean_st_ref_swap(v___y_5329_, v_cache_5387_);
lean_dec(v___x_5388_);
lean_inc(v___x_5372_);
v___x_5389_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Hyp_applyDSimpResult___redArg(v___x_5372_, v_fst_5383_);
lean_dec(v_fst_5383_);
if (lean_obj_tag(v___x_5389_) == 0)
{
lean_object* v_a_5390_; lean_object* v_type_5391_; lean_object* v_value_5392_; uint8_t v___x_5393_; 
v_a_5390_ = lean_ctor_get(v___x_5389_, 0);
lean_inc(v_a_5390_);
lean_dec_ref_known(v___x_5389_, 1);
v_type_5391_ = lean_ctor_get(v_a_5390_, 1);
v_value_5392_ = lean_ctor_get(v_a_5390_, 2);
v___x_5393_ = l_Lean_Expr_isFalse(v_type_5391_);
if (v___x_5393_ == 0)
{
lean_object* v___f_5394_; uint8_t v___x_5395_; 
lean_del_object(v___x_5385_);
lean_inc(v_a_5390_);
lean_inc(v_snd_5367_);
v___f_5394_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0___boxed), 17, 3);
lean_closure_set(v___f_5394_, 0, v_snd_5367_);
lean_closure_set(v___f_5394_, 1, v_a_5390_);
lean_closure_set(v___f_5394_, 2, v___x_5371_);
v___x_5395_ = lean_expr_eqv(v_type_5376_, v_type_5391_);
if (v___x_5395_ == 0)
{
lean_object* v_toCold_5396_; lean_object* v_options_5397_; lean_object* v_inheritedTraceOptions_5398_; uint8_t v_hasTrace_5399_; 
lean_inc_ref(v_type_5391_);
lean_dec(v_a_5390_);
lean_dec(v_snd_5367_);
v_toCold_5396_ = lean_ctor_get(v___y_5339_, 0);
v_options_5397_ = lean_ctor_get(v_toCold_5396_, 2);
v_inheritedTraceOptions_5398_ = lean_ctor_get(v_toCold_5396_, 11);
v_hasTrace_5399_ = lean_ctor_get_uint8(v_options_5397_, sizeof(void*)*1);
if (v_hasTrace_5399_ == 0)
{
lean_dec_ref(v_type_5391_);
lean_del_object(v___x_5369_);
goto v___jp_5400_;
}
else
{
lean_object* v___x_5403_; lean_object* v___x_5404_; uint8_t v___x_5405_; 
v___x_5403_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_5404_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_5405_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5398_, v_options_5397_, v___x_5404_);
if (v___x_5405_ == 0)
{
lean_dec_ref(v_type_5391_);
lean_del_object(v___x_5369_);
goto v___jp_5400_;
}
else
{
lean_object* v___x_5406_; lean_object* v___x_5407_; lean_object* v___x_5409_; 
lean_inc_ref(v_type_5376_);
v___x_5406_ = l_Lean_MessageData_ofExpr(v_type_5376_);
v___x_5407_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_flatMapHyps___redArg___lam__5___closed__1);
if (v_isShared_5370_ == 0)
{
lean_ctor_set_tag(v___x_5369_, 7);
lean_ctor_set(v___x_5369_, 1, v___x_5407_);
lean_ctor_set(v___x_5369_, 0, v___x_5406_);
v___x_5409_ = v___x_5369_;
goto v_reusejp_5408_;
}
else
{
lean_object* v_reuseFailAlloc_5423_; 
v_reuseFailAlloc_5423_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5423_, 0, v___x_5406_);
lean_ctor_set(v_reuseFailAlloc_5423_, 1, v___x_5407_);
v___x_5409_ = v_reuseFailAlloc_5423_;
goto v_reusejp_5408_;
}
v_reusejp_5408_:
{
lean_object* v___x_5410_; lean_object* v___x_5411_; lean_object* v___x_5412_; 
v___x_5410_ = l_Lean_MessageData_ofExpr(v_type_5391_);
v___x_5411_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5411_, 0, v___x_5409_);
lean_ctor_set(v___x_5411_, 1, v___x_5410_);
v___x_5412_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___redArg(v___x_5403_, v___x_5411_, v___y_5337_, v___y_5338_, v___y_5339_, v___y_5340_);
if (lean_obj_tag(v___x_5412_) == 0)
{
lean_object* v_a_5413_; lean_object* v___x_5414_; 
v_a_5413_ = lean_ctor_get(v___x_5412_, 0);
lean_inc(v_a_5413_);
lean_dec_ref_known(v___x_5412_, 1);
v___x_5414_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1(v___x_5365_, v___f_5394_, v_a_5413_, v___y_5329_, v___y_5330_, v___y_5331_, v___y_5332_, v___y_5333_, v___y_5334_, v___y_5335_, v___y_5336_, v___y_5337_, v___y_5338_, v___y_5339_, v___y_5340_);
v___y_5343_ = v___x_5414_;
goto v___jp_5342_;
}
else
{
lean_object* v_a_5415_; lean_object* v___x_5417_; uint8_t v_isShared_5418_; uint8_t v_isSharedCheck_5422_; 
lean_dec_ref(v___f_5394_);
lean_dec(v_a_5327_);
lean_dec_ref(v_config_5326_);
lean_dec_ref(v_methods_5325_);
v_a_5415_ = lean_ctor_get(v___x_5412_, 0);
v_isSharedCheck_5422_ = !lean_is_exclusive(v___x_5412_);
if (v_isSharedCheck_5422_ == 0)
{
v___x_5417_ = v___x_5412_;
v_isShared_5418_ = v_isSharedCheck_5422_;
goto v_resetjp_5416_;
}
else
{
lean_inc(v_a_5415_);
lean_dec(v___x_5412_);
v___x_5417_ = lean_box(0);
v_isShared_5418_ = v_isSharedCheck_5422_;
goto v_resetjp_5416_;
}
v_resetjp_5416_:
{
lean_object* v___x_5420_; 
if (v_isShared_5418_ == 0)
{
v___x_5420_ = v___x_5417_;
goto v_reusejp_5419_;
}
else
{
lean_object* v_reuseFailAlloc_5421_; 
v_reuseFailAlloc_5421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5421_, 0, v_a_5415_);
v___x_5420_ = v_reuseFailAlloc_5421_;
goto v_reusejp_5419_;
}
v_reusejp_5419_:
{
return v___x_5420_;
}
}
}
}
}
}
v___jp_5400_:
{
lean_object* v___x_5401_; lean_object* v___x_5402_; 
v___x_5401_ = lean_box(0);
v___x_5402_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__1(v___x_5365_, v___f_5394_, v___x_5401_, v___y_5329_, v___y_5330_, v___y_5331_, v___y_5332_, v___y_5333_, v___y_5334_, v___y_5335_, v___y_5336_, v___y_5337_, v___y_5338_, v___y_5339_, v___y_5340_);
v___y_5343_ = v___x_5402_;
goto v___jp_5342_;
}
}
else
{
lean_object* v___x_5424_; lean_object* v___x_5425_; 
lean_dec_ref(v___f_5394_);
lean_del_object(v___x_5369_);
v___x_5424_ = lean_box(0);
v___x_5425_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__1___redArg___lam__0(v_snd_5367_, v_a_5390_, v___x_5371_, v___x_5424_, v___y_5329_, v___y_5330_, v___y_5331_, v___y_5332_, v___y_5333_, v___y_5334_, v___y_5335_, v___y_5336_, v___y_5337_, v___y_5338_, v___y_5339_, v___y_5340_);
v___y_5343_ = v___x_5425_;
goto v___jp_5342_;
}
}
else
{
lean_object* v___x_5426_; 
lean_inc_ref(v_value_5392_);
lean_dec(v_a_5390_);
lean_del_object(v___x_5369_);
lean_dec(v_a_5327_);
lean_dec_ref(v_config_5326_);
lean_dec_ref(v_methods_5325_);
v___x_5426_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(v_value_5392_, v___y_5331_, v___y_5332_, v___y_5333_, v___y_5334_, v___y_5335_, v___y_5336_, v___y_5337_, v___y_5338_, v___y_5339_, v___y_5340_);
if (lean_obj_tag(v___x_5426_) == 0)
{
lean_object* v___x_5428_; uint8_t v_isShared_5429_; uint8_t v_isSharedCheck_5438_; 
v_isSharedCheck_5438_ = !lean_is_exclusive(v___x_5426_);
if (v_isSharedCheck_5438_ == 0)
{
lean_object* v_unused_5439_; 
v_unused_5439_ = lean_ctor_get(v___x_5426_, 0);
lean_dec(v_unused_5439_);
v___x_5428_ = v___x_5426_;
v_isShared_5429_ = v_isSharedCheck_5438_;
goto v_resetjp_5427_;
}
else
{
lean_dec(v___x_5426_);
v___x_5428_ = lean_box(0);
v_isShared_5429_ = v_isSharedCheck_5438_;
goto v_resetjp_5427_;
}
v_resetjp_5427_:
{
lean_object* v___x_5430_; lean_object* v___x_5431_; lean_object* v___x_5433_; 
v___x_5430_ = lean_box(v___x_5365_);
v___x_5431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5431_, 0, v___x_5430_);
if (v_isShared_5386_ == 0)
{
lean_ctor_set(v___x_5385_, 1, v_snd_5367_);
lean_ctor_set(v___x_5385_, 0, v___x_5431_);
v___x_5433_ = v___x_5385_;
goto v_reusejp_5432_;
}
else
{
lean_object* v_reuseFailAlloc_5437_; 
v_reuseFailAlloc_5437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5437_, 0, v___x_5431_);
lean_ctor_set(v_reuseFailAlloc_5437_, 1, v_snd_5367_);
v___x_5433_ = v_reuseFailAlloc_5437_;
goto v_reusejp_5432_;
}
v_reusejp_5432_:
{
lean_object* v___x_5435_; 
if (v_isShared_5429_ == 0)
{
lean_ctor_set(v___x_5428_, 0, v___x_5433_);
v___x_5435_ = v___x_5428_;
goto v_reusejp_5434_;
}
else
{
lean_object* v_reuseFailAlloc_5436_; 
v_reuseFailAlloc_5436_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5436_, 0, v___x_5433_);
v___x_5435_ = v_reuseFailAlloc_5436_;
goto v_reusejp_5434_;
}
v_reusejp_5434_:
{
return v___x_5435_;
}
}
}
}
else
{
lean_object* v_a_5440_; lean_object* v___x_5442_; uint8_t v_isShared_5443_; uint8_t v_isSharedCheck_5447_; 
lean_del_object(v___x_5385_);
lean_dec(v_snd_5367_);
v_a_5440_ = lean_ctor_get(v___x_5426_, 0);
v_isSharedCheck_5447_ = !lean_is_exclusive(v___x_5426_);
if (v_isSharedCheck_5447_ == 0)
{
v___x_5442_ = v___x_5426_;
v_isShared_5443_ = v_isSharedCheck_5447_;
goto v_resetjp_5441_;
}
else
{
lean_inc(v_a_5440_);
lean_dec(v___x_5426_);
v___x_5442_ = lean_box(0);
v_isShared_5443_ = v_isSharedCheck_5447_;
goto v_resetjp_5441_;
}
v_resetjp_5441_:
{
lean_object* v___x_5445_; 
if (v_isShared_5443_ == 0)
{
v___x_5445_ = v___x_5442_;
goto v_reusejp_5444_;
}
else
{
lean_object* v_reuseFailAlloc_5446_; 
v_reuseFailAlloc_5446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5446_, 0, v_a_5440_);
v___x_5445_ = v_reuseFailAlloc_5446_;
goto v_reusejp_5444_;
}
v_reusejp_5444_:
{
return v___x_5445_;
}
}
}
}
}
else
{
lean_object* v_a_5448_; lean_object* v___x_5450_; uint8_t v_isShared_5451_; uint8_t v_isSharedCheck_5455_; 
lean_del_object(v___x_5385_);
lean_del_object(v___x_5369_);
lean_dec(v_snd_5367_);
lean_dec(v_a_5327_);
lean_dec_ref(v_config_5326_);
lean_dec_ref(v_methods_5325_);
v_a_5448_ = lean_ctor_get(v___x_5389_, 0);
v_isSharedCheck_5455_ = !lean_is_exclusive(v___x_5389_);
if (v_isSharedCheck_5455_ == 0)
{
v___x_5450_ = v___x_5389_;
v_isShared_5451_ = v_isSharedCheck_5455_;
goto v_resetjp_5449_;
}
else
{
lean_inc(v_a_5448_);
lean_dec(v___x_5389_);
v___x_5450_ = lean_box(0);
v_isShared_5451_ = v_isSharedCheck_5455_;
goto v_resetjp_5449_;
}
v_resetjp_5449_:
{
lean_object* v___x_5453_; 
if (v_isShared_5451_ == 0)
{
v___x_5453_ = v___x_5450_;
goto v_reusejp_5452_;
}
else
{
lean_object* v_reuseFailAlloc_5454_; 
v_reuseFailAlloc_5454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5454_, 0, v_a_5448_);
v___x_5453_ = v_reuseFailAlloc_5454_;
goto v_reusejp_5452_;
}
v_reusejp_5452_:
{
return v___x_5453_;
}
}
}
}
}
else
{
lean_object* v_a_5457_; lean_object* v___x_5459_; uint8_t v_isShared_5460_; uint8_t v_isSharedCheck_5464_; 
lean_del_object(v___x_5369_);
lean_dec(v_snd_5367_);
lean_dec(v_a_5327_);
lean_dec_ref(v_config_5326_);
lean_dec_ref(v_methods_5325_);
v_a_5457_ = lean_ctor_get(v___x_5380_, 0);
v_isSharedCheck_5464_ = !lean_is_exclusive(v___x_5380_);
if (v_isSharedCheck_5464_ == 0)
{
v___x_5459_ = v___x_5380_;
v_isShared_5460_ = v_isSharedCheck_5464_;
goto v_resetjp_5458_;
}
else
{
lean_inc(v_a_5457_);
lean_dec(v___x_5380_);
v___x_5459_ = lean_box(0);
v_isShared_5460_ = v_isSharedCheck_5464_;
goto v_resetjp_5458_;
}
v_resetjp_5458_:
{
lean_object* v___x_5462_; 
if (v_isShared_5460_ == 0)
{
v___x_5462_ = v___x_5459_;
goto v_reusejp_5461_;
}
else
{
lean_object* v_reuseFailAlloc_5463_; 
v_reuseFailAlloc_5463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5463_, 0, v_a_5457_);
v___x_5462_ = v_reuseFailAlloc_5463_;
goto v_reusejp_5461_;
}
v_reusejp_5461_:
{
return v___x_5462_;
}
}
}
}
}
v___jp_5342_:
{
if (lean_obj_tag(v___y_5343_) == 0)
{
lean_object* v_a_5344_; lean_object* v___x_5346_; uint8_t v_isShared_5347_; uint8_t v_isSharedCheck_5356_; 
v_a_5344_ = lean_ctor_get(v___y_5343_, 0);
v_isSharedCheck_5356_ = !lean_is_exclusive(v___y_5343_);
if (v_isSharedCheck_5356_ == 0)
{
v___x_5346_ = v___y_5343_;
v_isShared_5347_ = v_isSharedCheck_5356_;
goto v_resetjp_5345_;
}
else
{
lean_inc(v_a_5344_);
lean_dec(v___y_5343_);
v___x_5346_ = lean_box(0);
v_isShared_5347_ = v_isSharedCheck_5356_;
goto v_resetjp_5345_;
}
v_resetjp_5345_:
{
if (lean_obj_tag(v_a_5344_) == 0)
{
lean_object* v_a_5348_; lean_object* v___x_5350_; 
lean_dec(v_a_5327_);
lean_dec_ref(v_config_5326_);
lean_dec_ref(v_methods_5325_);
v_a_5348_ = lean_ctor_get(v_a_5344_, 0);
lean_inc(v_a_5348_);
lean_dec_ref_known(v_a_5344_, 1);
if (v_isShared_5347_ == 0)
{
lean_ctor_set(v___x_5346_, 0, v_a_5348_);
v___x_5350_ = v___x_5346_;
goto v_reusejp_5349_;
}
else
{
lean_object* v_reuseFailAlloc_5351_; 
v_reuseFailAlloc_5351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5351_, 0, v_a_5348_);
v___x_5350_ = v_reuseFailAlloc_5351_;
goto v_reusejp_5349_;
}
v_reusejp_5349_:
{
return v___x_5350_;
}
}
else
{
lean_object* v_a_5352_; lean_object* v___x_5353_; lean_object* v___x_5354_; 
lean_del_object(v___x_5346_);
v_a_5352_ = lean_ctor_get(v_a_5344_, 0);
lean_inc(v_a_5352_);
lean_dec_ref_known(v_a_5344_, 1);
v___x_5353_ = lean_unsigned_to_nat(1u);
v___x_5354_ = lean_nat_add(v_a_5327_, v___x_5353_);
lean_dec(v_a_5327_);
v_a_5327_ = v___x_5354_;
v_b_5328_ = v_a_5352_;
goto _start;
}
}
}
else
{
lean_object* v_a_5357_; lean_object* v___x_5359_; uint8_t v_isShared_5360_; uint8_t v_isSharedCheck_5364_; 
lean_dec(v_a_5327_);
lean_dec_ref(v_config_5326_);
lean_dec_ref(v_methods_5325_);
v_a_5357_ = lean_ctor_get(v___y_5343_, 0);
v_isSharedCheck_5364_ = !lean_is_exclusive(v___y_5343_);
if (v_isSharedCheck_5364_ == 0)
{
v___x_5359_ = v___y_5343_;
v_isShared_5360_ = v_isSharedCheck_5364_;
goto v_resetjp_5358_;
}
else
{
lean_inc(v_a_5357_);
lean_dec(v___y_5343_);
v___x_5359_ = lean_box(0);
v_isShared_5360_ = v_isSharedCheck_5364_;
goto v_resetjp_5358_;
}
v_resetjp_5358_:
{
lean_object* v___x_5362_; 
if (v_isShared_5360_ == 0)
{
v___x_5362_ = v___x_5359_;
goto v_reusejp_5361_;
}
else
{
lean_object* v_reuseFailAlloc_5363_; 
v_reuseFailAlloc_5363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5363_, 0, v_a_5357_);
v___x_5362_ = v_reuseFailAlloc_5363_;
goto v_reusejp_5361_;
}
v_reusejp_5361_:
{
return v___x_5362_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___redArg___boxed(lean_object** _args){
lean_object* v_upperBound_5467_ = _args[0];
lean_object* v___x_5468_ = _args[1];
lean_object* v_methods_5469_ = _args[2];
lean_object* v_config_5470_ = _args[3];
lean_object* v_a_5471_ = _args[4];
lean_object* v_b_5472_ = _args[5];
lean_object* v___y_5473_ = _args[6];
lean_object* v___y_5474_ = _args[7];
lean_object* v___y_5475_ = _args[8];
lean_object* v___y_5476_ = _args[9];
lean_object* v___y_5477_ = _args[10];
lean_object* v___y_5478_ = _args[11];
lean_object* v___y_5479_ = _args[12];
lean_object* v___y_5480_ = _args[13];
lean_object* v___y_5481_ = _args[14];
lean_object* v___y_5482_ = _args[15];
lean_object* v___y_5483_ = _args[16];
lean_object* v___y_5484_ = _args[17];
lean_object* v___y_5485_ = _args[18];
_start:
{
lean_object* v_res_5486_; 
v_res_5486_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___redArg(v_upperBound_5467_, v___x_5468_, v_methods_5469_, v_config_5470_, v_a_5471_, v_b_5472_, v___y_5473_, v___y_5474_, v___y_5475_, v___y_5476_, v___y_5477_, v___y_5478_, v___y_5479_, v___y_5480_, v___y_5481_, v___y_5482_, v___y_5483_, v___y_5484_);
lean_dec(v___y_5484_);
lean_dec_ref(v___y_5483_);
lean_dec(v___y_5482_);
lean_dec_ref(v___y_5481_);
lean_dec(v___y_5480_);
lean_dec_ref(v___y_5479_);
lean_dec(v___y_5478_);
lean_dec_ref(v___y_5477_);
lean_dec(v___y_5476_);
lean_dec(v___y_5475_);
lean_dec_ref(v___y_5474_);
lean_dec(v___y_5473_);
lean_dec_ref(v___x_5468_);
lean_dec(v_upperBound_5467_);
return v_res_5486_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go(lean_object* v_methods_5487_, lean_object* v_config_5488_, lean_object* v_a_5489_, lean_object* v_a_5490_, lean_object* v_a_5491_, lean_object* v_a_5492_, lean_object* v_a_5493_, lean_object* v_a_5494_, lean_object* v_a_5495_, lean_object* v_a_5496_, lean_object* v_a_5497_, lean_object* v_a_5498_, lean_object* v_a_5499_, lean_object* v_a_5500_){
_start:
{
lean_object* v___x_5502_; lean_object* v_hypotheses_5503_; lean_object* v___x_5504_; lean_object* v_newHyps_5505_; lean_object* v___x_5506_; lean_object* v___x_5507_; lean_object* v___x_5508_; lean_object* v___x_5509_; 
v___x_5502_ = lean_st_ref_get(v_a_5491_);
v_hypotheses_5503_ = lean_ctor_get(v___x_5502_, 3);
lean_inc_ref(v_hypotheses_5503_);
lean_dec(v___x_5502_);
v___x_5504_ = lean_array_get_size(v_hypotheses_5503_);
v_newHyps_5505_ = lean_mk_empty_array_with_capacity(v___x_5504_);
v___x_5506_ = lean_unsigned_to_nat(0u);
v___x_5507_ = lean_box(0);
v___x_5508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5508_, 0, v___x_5507_);
lean_ctor_set(v___x_5508_, 1, v_newHyps_5505_);
v___x_5509_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___redArg(v___x_5504_, v_hypotheses_5503_, v_methods_5487_, v_config_5488_, v___x_5506_, v___x_5508_, v_a_5489_, v_a_5490_, v_a_5491_, v_a_5492_, v_a_5493_, v_a_5494_, v_a_5495_, v_a_5496_, v_a_5497_, v_a_5498_, v_a_5499_, v_a_5500_);
lean_dec_ref(v_hypotheses_5503_);
if (lean_obj_tag(v___x_5509_) == 0)
{
lean_object* v_a_5510_; lean_object* v___x_5512_; uint8_t v_isShared_5513_; uint8_t v_isSharedCheck_5540_; 
v_a_5510_ = lean_ctor_get(v___x_5509_, 0);
v_isSharedCheck_5540_ = !lean_is_exclusive(v___x_5509_);
if (v_isSharedCheck_5540_ == 0)
{
v___x_5512_ = v___x_5509_;
v_isShared_5513_ = v_isSharedCheck_5540_;
goto v_resetjp_5511_;
}
else
{
lean_inc(v_a_5510_);
lean_dec(v___x_5509_);
v___x_5512_ = lean_box(0);
v_isShared_5513_ = v_isSharedCheck_5540_;
goto v_resetjp_5511_;
}
v_resetjp_5511_:
{
lean_object* v_fst_5514_; 
v_fst_5514_ = lean_ctor_get(v_a_5510_, 0);
if (lean_obj_tag(v_fst_5514_) == 0)
{
lean_object* v_snd_5515_; lean_object* v___x_5516_; lean_object* v_caches_5517_; lean_object* v_typeAnalysis_5518_; lean_object* v_target_5519_; uint8_t v_didChange_5520_; lean_object* v_eprBvProblem_5521_; lean_object* v___x_5523_; uint8_t v_isShared_5524_; uint8_t v_isSharedCheck_5534_; 
v_snd_5515_ = lean_ctor_get(v_a_5510_, 1);
lean_inc(v_snd_5515_);
lean_dec(v_a_5510_);
v___x_5516_ = lean_st_ref_take(v_a_5491_);
v_caches_5517_ = lean_ctor_get(v___x_5516_, 0);
v_typeAnalysis_5518_ = lean_ctor_get(v___x_5516_, 1);
v_target_5519_ = lean_ctor_get(v___x_5516_, 2);
v_didChange_5520_ = lean_ctor_get_uint8(v___x_5516_, sizeof(void*)*5);
v_eprBvProblem_5521_ = lean_ctor_get(v___x_5516_, 4);
v_isSharedCheck_5534_ = !lean_is_exclusive(v___x_5516_);
if (v_isSharedCheck_5534_ == 0)
{
lean_object* v_unused_5535_; 
v_unused_5535_ = lean_ctor_get(v___x_5516_, 3);
lean_dec(v_unused_5535_);
v___x_5523_ = v___x_5516_;
v_isShared_5524_ = v_isSharedCheck_5534_;
goto v_resetjp_5522_;
}
else
{
lean_inc(v_eprBvProblem_5521_);
lean_inc(v_target_5519_);
lean_inc(v_typeAnalysis_5518_);
lean_inc(v_caches_5517_);
lean_dec(v___x_5516_);
v___x_5523_ = lean_box(0);
v_isShared_5524_ = v_isSharedCheck_5534_;
goto v_resetjp_5522_;
}
v_resetjp_5522_:
{
lean_object* v___x_5526_; 
if (v_isShared_5524_ == 0)
{
lean_ctor_set(v___x_5523_, 3, v_snd_5515_);
v___x_5526_ = v___x_5523_;
goto v_reusejp_5525_;
}
else
{
lean_object* v_reuseFailAlloc_5533_; 
v_reuseFailAlloc_5533_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_5533_, 0, v_caches_5517_);
lean_ctor_set(v_reuseFailAlloc_5533_, 1, v_typeAnalysis_5518_);
lean_ctor_set(v_reuseFailAlloc_5533_, 2, v_target_5519_);
lean_ctor_set(v_reuseFailAlloc_5533_, 3, v_snd_5515_);
lean_ctor_set(v_reuseFailAlloc_5533_, 4, v_eprBvProblem_5521_);
lean_ctor_set_uint8(v_reuseFailAlloc_5533_, sizeof(void*)*5, v_didChange_5520_);
v___x_5526_ = v_reuseFailAlloc_5533_;
goto v_reusejp_5525_;
}
v_reusejp_5525_:
{
lean_object* v___x_5527_; uint8_t v___x_5528_; lean_object* v___x_5529_; lean_object* v___x_5531_; 
v___x_5527_ = lean_st_ref_put(v_a_5491_, v___x_5526_);
v___x_5528_ = 0;
v___x_5529_ = lean_box(v___x_5528_);
if (v_isShared_5513_ == 0)
{
lean_ctor_set(v___x_5512_, 0, v___x_5529_);
v___x_5531_ = v___x_5512_;
goto v_reusejp_5530_;
}
else
{
lean_object* v_reuseFailAlloc_5532_; 
v_reuseFailAlloc_5532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5532_, 0, v___x_5529_);
v___x_5531_ = v_reuseFailAlloc_5532_;
goto v_reusejp_5530_;
}
v_reusejp_5530_:
{
return v___x_5531_;
}
}
}
}
else
{
lean_object* v_val_5536_; lean_object* v___x_5538_; 
lean_inc_ref(v_fst_5514_);
lean_dec(v_a_5510_);
v_val_5536_ = lean_ctor_get(v_fst_5514_, 0);
lean_inc(v_val_5536_);
lean_dec_ref_known(v_fst_5514_, 1);
if (v_isShared_5513_ == 0)
{
lean_ctor_set(v___x_5512_, 0, v_val_5536_);
v___x_5538_ = v___x_5512_;
goto v_reusejp_5537_;
}
else
{
lean_object* v_reuseFailAlloc_5539_; 
v_reuseFailAlloc_5539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5539_, 0, v_val_5536_);
v___x_5538_ = v_reuseFailAlloc_5539_;
goto v_reusejp_5537_;
}
v_reusejp_5537_:
{
return v___x_5538_;
}
}
}
}
else
{
lean_object* v_a_5541_; lean_object* v___x_5543_; uint8_t v_isShared_5544_; uint8_t v_isSharedCheck_5548_; 
v_a_5541_ = lean_ctor_get(v___x_5509_, 0);
v_isSharedCheck_5548_ = !lean_is_exclusive(v___x_5509_);
if (v_isSharedCheck_5548_ == 0)
{
v___x_5543_ = v___x_5509_;
v_isShared_5544_ = v_isSharedCheck_5548_;
goto v_resetjp_5542_;
}
else
{
lean_inc(v_a_5541_);
lean_dec(v___x_5509_);
v___x_5543_ = lean_box(0);
v_isShared_5544_ = v_isSharedCheck_5548_;
goto v_resetjp_5542_;
}
v_resetjp_5542_:
{
lean_object* v___x_5546_; 
if (v_isShared_5544_ == 0)
{
v___x_5546_ = v___x_5543_;
goto v_reusejp_5545_;
}
else
{
lean_object* v_reuseFailAlloc_5547_; 
v_reuseFailAlloc_5547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5547_, 0, v_a_5541_);
v___x_5546_ = v_reuseFailAlloc_5547_;
goto v_reusejp_5545_;
}
v_reusejp_5545_:
{
return v___x_5546_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go___boxed(lean_object* v_methods_5549_, lean_object* v_config_5550_, lean_object* v_a_5551_, lean_object* v_a_5552_, lean_object* v_a_5553_, lean_object* v_a_5554_, lean_object* v_a_5555_, lean_object* v_a_5556_, lean_object* v_a_5557_, lean_object* v_a_5558_, lean_object* v_a_5559_, lean_object* v_a_5560_, lean_object* v_a_5561_, lean_object* v_a_5562_, lean_object* v_a_5563_){
_start:
{
lean_object* v_res_5564_; 
v_res_5564_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go(v_methods_5549_, v_config_5550_, v_a_5551_, v_a_5552_, v_a_5553_, v_a_5554_, v_a_5555_, v_a_5556_, v_a_5557_, v_a_5558_, v_a_5559_, v_a_5560_, v_a_5561_, v_a_5562_);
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
lean_dec(v_a_5551_);
return v_res_5564_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0(lean_object* v_cls_5565_, lean_object* v_msg_5566_, lean_object* v___y_5567_, lean_object* v___y_5568_, lean_object* v___y_5569_, lean_object* v___y_5570_, lean_object* v___y_5571_, lean_object* v___y_5572_, lean_object* v___y_5573_, lean_object* v___y_5574_, lean_object* v___y_5575_, lean_object* v___y_5576_, lean_object* v___y_5577_, lean_object* v___y_5578_){
_start:
{
lean_object* v___x_5580_; 
v___x_5580_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___redArg(v_cls_5565_, v_msg_5566_, v___y_5575_, v___y_5576_, v___y_5577_, v___y_5578_);
return v___x_5580_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0___boxed(lean_object* v_cls_5581_, lean_object* v_msg_5582_, lean_object* v___y_5583_, lean_object* v___y_5584_, lean_object* v___y_5585_, lean_object* v___y_5586_, lean_object* v___y_5587_, lean_object* v___y_5588_, lean_object* v___y_5589_, lean_object* v___y_5590_, lean_object* v___y_5591_, lean_object* v___y_5592_, lean_object* v___y_5593_, lean_object* v___y_5594_, lean_object* v___y_5595_){
_start:
{
lean_object* v_res_5596_; 
v_res_5596_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__0(v_cls_5581_, v_msg_5582_, v___y_5583_, v___y_5584_, v___y_5585_, v___y_5586_, v___y_5587_, v___y_5588_, v___y_5589_, v___y_5590_, v___y_5591_, v___y_5592_, v___y_5593_, v___y_5594_);
lean_dec(v___y_5594_);
lean_dec_ref(v___y_5593_);
lean_dec(v___y_5592_);
lean_dec_ref(v___y_5591_);
lean_dec(v___y_5590_);
lean_dec_ref(v___y_5589_);
lean_dec(v___y_5588_);
lean_dec_ref(v___y_5587_);
lean_dec(v___y_5586_);
lean_dec(v___y_5585_);
lean_dec_ref(v___y_5584_);
lean_dec(v___y_5583_);
return v_res_5596_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1(lean_object* v_upperBound_5597_, lean_object* v___x_5598_, lean_object* v_methods_5599_, lean_object* v_config_5600_, lean_object* v_inst_5601_, lean_object* v_R_5602_, lean_object* v_a_5603_, lean_object* v_b_5604_, lean_object* v_c_5605_, lean_object* v___y_5606_, lean_object* v___y_5607_, lean_object* v___y_5608_, lean_object* v___y_5609_, lean_object* v___y_5610_, lean_object* v___y_5611_, lean_object* v___y_5612_, lean_object* v___y_5613_, lean_object* v___y_5614_, lean_object* v___y_5615_, lean_object* v___y_5616_, lean_object* v___y_5617_){
_start:
{
lean_object* v___x_5619_; 
v___x_5619_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___redArg(v_upperBound_5597_, v___x_5598_, v_methods_5599_, v_config_5600_, v_a_5603_, v_b_5604_, v___y_5606_, v___y_5607_, v___y_5608_, v___y_5609_, v___y_5610_, v___y_5611_, v___y_5612_, v___y_5613_, v___y_5614_, v___y_5615_, v___y_5616_, v___y_5617_);
return v___x_5619_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1___boxed(lean_object** _args){
lean_object* v_upperBound_5620_ = _args[0];
lean_object* v___x_5621_ = _args[1];
lean_object* v_methods_5622_ = _args[2];
lean_object* v_config_5623_ = _args[3];
lean_object* v_inst_5624_ = _args[4];
lean_object* v_R_5625_ = _args[5];
lean_object* v_a_5626_ = _args[6];
lean_object* v_b_5627_ = _args[7];
lean_object* v_c_5628_ = _args[8];
lean_object* v___y_5629_ = _args[9];
lean_object* v___y_5630_ = _args[10];
lean_object* v___y_5631_ = _args[11];
lean_object* v___y_5632_ = _args[12];
lean_object* v___y_5633_ = _args[13];
lean_object* v___y_5634_ = _args[14];
lean_object* v___y_5635_ = _args[15];
lean_object* v___y_5636_ = _args[16];
lean_object* v___y_5637_ = _args[17];
lean_object* v___y_5638_ = _args[18];
lean_object* v___y_5639_ = _args[19];
lean_object* v___y_5640_ = _args[20];
lean_object* v___y_5641_ = _args[21];
_start:
{
lean_object* v_res_5642_; 
v_res_5642_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go_spec__1(v_upperBound_5620_, v___x_5621_, v_methods_5622_, v_config_5623_, v_inst_5624_, v_R_5625_, v_a_5626_, v_b_5627_, v_c_5628_, v___y_5629_, v___y_5630_, v___y_5631_, v___y_5632_, v___y_5633_, v___y_5634_, v___y_5635_, v___y_5636_, v___y_5637_, v___y_5638_, v___y_5639_, v___y_5640_);
lean_dec(v___y_5640_);
lean_dec_ref(v___y_5639_);
lean_dec(v___y_5638_);
lean_dec_ref(v___y_5637_);
lean_dec(v___y_5636_);
lean_dec_ref(v___y_5635_);
lean_dec(v___y_5634_);
lean_dec_ref(v___y_5633_);
lean_dec(v___y_5632_);
lean_dec(v___y_5631_);
lean_dec_ref(v___y_5630_);
lean_dec(v___y_5629_);
lean_dec_ref(v___x_5621_);
lean_dec(v_upperBound_5620_);
return v_res_5642_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps(lean_object* v_methods_5643_, lean_object* v_config_5644_, lean_object* v_a_5645_, lean_object* v_a_5646_, lean_object* v_a_5647_, lean_object* v_a_5648_, lean_object* v_a_5649_, lean_object* v_a_5650_, lean_object* v_a_5651_, lean_object* v_a_5652_, lean_object* v_a_5653_, lean_object* v_a_5654_, lean_object* v_a_5655_){
_start:
{
lean_object* v___x_5657_; lean_object* v___x_5658_; lean_object* v___x_5659_; 
v___x_5657_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg___closed__1);
v___x_5658_ = lean_st_mk_ref(v___x_5657_);
v___x_5659_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps_go(v_methods_5643_, v_config_5644_, v___x_5658_, v_a_5645_, v_a_5646_, v_a_5647_, v_a_5648_, v_a_5649_, v_a_5650_, v_a_5651_, v_a_5652_, v_a_5653_, v_a_5654_, v_a_5655_);
if (lean_obj_tag(v___x_5659_) == 0)
{
lean_object* v_a_5660_; lean_object* v___x_5662_; uint8_t v_isShared_5663_; uint8_t v_isSharedCheck_5668_; 
v_a_5660_ = lean_ctor_get(v___x_5659_, 0);
v_isSharedCheck_5668_ = !lean_is_exclusive(v___x_5659_);
if (v_isSharedCheck_5668_ == 0)
{
v___x_5662_ = v___x_5659_;
v_isShared_5663_ = v_isSharedCheck_5668_;
goto v_resetjp_5661_;
}
else
{
lean_inc(v_a_5660_);
lean_dec(v___x_5659_);
v___x_5662_ = lean_box(0);
v_isShared_5663_ = v_isSharedCheck_5668_;
goto v_resetjp_5661_;
}
v_resetjp_5661_:
{
lean_object* v___x_5664_; lean_object* v___x_5666_; 
v___x_5664_ = lean_st_ref_get(v___x_5658_);
lean_dec(v___x_5658_);
lean_dec(v___x_5664_);
if (v_isShared_5663_ == 0)
{
v___x_5666_ = v___x_5662_;
goto v_reusejp_5665_;
}
else
{
lean_object* v_reuseFailAlloc_5667_; 
v_reuseFailAlloc_5667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5667_, 0, v_a_5660_);
v___x_5666_ = v_reuseFailAlloc_5667_;
goto v_reusejp_5665_;
}
v_reusejp_5665_:
{
return v___x_5666_;
}
}
}
else
{
lean_dec(v___x_5658_);
return v___x_5659_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps___boxed(lean_object* v_methods_5669_, lean_object* v_config_5670_, lean_object* v_a_5671_, lean_object* v_a_5672_, lean_object* v_a_5673_, lean_object* v_a_5674_, lean_object* v_a_5675_, lean_object* v_a_5676_, lean_object* v_a_5677_, lean_object* v_a_5678_, lean_object* v_a_5679_, lean_object* v_a_5680_, lean_object* v_a_5681_, lean_object* v_a_5682_){
_start:
{
lean_object* v_res_5683_; 
v_res_5683_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapDSimpHyps(v_methods_5669_, v_config_5670_, v_a_5671_, v_a_5672_, v_a_5673_, v_a_5674_, v_a_5675_, v_a_5676_, v_a_5677_, v_a_5678_, v_a_5679_, v_a_5680_, v_a_5681_);
lean_dec(v_a_5681_);
lean_dec_ref(v_a_5680_);
lean_dec(v_a_5679_);
lean_dec_ref(v_a_5678_);
lean_dec(v_a_5677_);
lean_dec_ref(v_a_5676_);
lean_dec(v_a_5675_);
lean_dec_ref(v_a_5674_);
lean_dec(v_a_5673_);
lean_dec(v_a_5672_);
lean_dec_ref(v_a_5671_);
return v_res_5683_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__1(void){
_start:
{
lean_object* v___x_5685_; lean_object* v___x_5686_; 
v___x_5685_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__0));
v___x_5686_ = l_Lean_stringToMessageData(v___x_5685_);
return v___x_5686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0(lean_object* v_name_5687_, lean_object* v_x_5688_, lean_object* v___y_5689_, lean_object* v___y_5690_, lean_object* v___y_5691_, lean_object* v___y_5692_, lean_object* v___y_5693_, lean_object* v___y_5694_, lean_object* v___y_5695_, lean_object* v___y_5696_, lean_object* v___y_5697_, lean_object* v___y_5698_, lean_object* v___y_5699_){
_start:
{
lean_object* v___x_5701_; lean_object* v___x_5702_; lean_object* v___x_5703_; lean_object* v___x_5704_; 
v___x_5701_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___closed__1);
v___x_5702_ = l_Lean_MessageData_ofName(v_name_5687_);
v___x_5703_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5703_, 0, v___x_5701_);
lean_ctor_set(v___x_5703_, 1, v___x_5702_);
v___x_5704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5704_, 0, v___x_5703_);
return v___x_5704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___boxed(lean_object* v_name_5705_, lean_object* v_x_5706_, lean_object* v___y_5707_, lean_object* v___y_5708_, lean_object* v___y_5709_, lean_object* v___y_5710_, lean_object* v___y_5711_, lean_object* v___y_5712_, lean_object* v___y_5713_, lean_object* v___y_5714_, lean_object* v___y_5715_, lean_object* v___y_5716_, lean_object* v___y_5717_, lean_object* v___y_5718_){
_start:
{
lean_object* v_res_5719_; 
v_res_5719_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0(v_name_5705_, v_x_5706_, v___y_5707_, v___y_5708_, v___y_5709_, v___y_5710_, v___y_5711_, v___y_5712_, v___y_5713_, v___y_5714_, v___y_5715_, v___y_5716_, v___y_5717_);
lean_dec(v___y_5717_);
lean_dec_ref(v___y_5716_);
lean_dec(v___y_5715_);
lean_dec_ref(v___y_5714_);
lean_dec(v___y_5713_);
lean_dec_ref(v___y_5712_);
lean_dec(v___y_5711_);
lean_dec_ref(v___y_5710_);
lean_dec(v___y_5709_);
lean_dec(v___y_5708_);
lean_dec_ref(v___y_5707_);
lean_dec_ref(v_x_5706_);
return v_res_5719_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__0(void){
_start:
{
lean_object* v___x_5720_; 
v___x_5720_ = l_instMonadExceptOfEIO___redArg();
return v___x_5720_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__1(void){
_start:
{
lean_object* v___x_5721_; lean_object* v___x_5722_; 
v___x_5721_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__0, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__0);
v___x_5722_ = l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(v___x_5721_);
return v___x_5722_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__2(void){
_start:
{
lean_object* v___x_5723_; lean_object* v___x_5724_; 
v___x_5723_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__1);
v___x_5724_ = l_Lean_instMonadAlwaysExceptReaderT___redArg(v___x_5723_);
return v___x_5724_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__3(void){
_start:
{
lean_object* v___x_5725_; lean_object* v___x_5726_; 
v___x_5725_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__2);
v___x_5726_ = l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(v___x_5725_);
return v___x_5726_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__4(void){
_start:
{
lean_object* v___x_5727_; lean_object* v___x_5728_; 
v___x_5727_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__3);
v___x_5728_ = l_Lean_instMonadAlwaysExceptReaderT___redArg(v___x_5727_);
return v___x_5728_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__5(void){
_start:
{
lean_object* v___x_5729_; lean_object* v___x_5730_; 
v___x_5729_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__4, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__4);
v___x_5730_ = l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(v___x_5729_);
return v___x_5730_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__6(void){
_start:
{
lean_object* v___x_5731_; lean_object* v___x_5732_; 
v___x_5731_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__5, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__5);
v___x_5732_ = l_Lean_instMonadAlwaysExceptReaderT___redArg(v___x_5731_);
return v___x_5732_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__7(void){
_start:
{
lean_object* v___x_5733_; lean_object* v___x_5734_; 
v___x_5733_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__6, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__6);
v___x_5734_ = l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(v___x_5733_);
return v___x_5734_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__8(void){
_start:
{
lean_object* v___x_5735_; lean_object* v___x_5736_; 
v___x_5735_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__7, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__7);
v___x_5736_ = l_Lean_instMonadAlwaysExceptReaderT___redArg(v___x_5735_);
return v___x_5736_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__9(void){
_start:
{
lean_object* v___x_5737_; lean_object* v___x_5738_; 
v___x_5737_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__8, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__8);
v___x_5738_ = l_Lean_instMonadAlwaysExceptReaderT___redArg(v___x_5737_);
return v___x_5738_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__10(void){
_start:
{
lean_object* v___x_5739_; lean_object* v___x_5740_; 
v___x_5739_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__9, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__9_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__9);
v___x_5740_ = l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(v___x_5739_);
return v___x_5740_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__11(void){
_start:
{
lean_object* v___x_5741_; lean_object* v___x_5742_; 
v___x_5741_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__10, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__10);
v___x_5742_ = l_Lean_instMonadAlwaysExceptReaderT___redArg(v___x_5741_);
return v___x_5742_;
}
}
static double _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__13(void){
_start:
{
lean_object* v___x_5744_; double v___x_5745_; 
v___x_5744_ = lean_unsigned_to_nat(1000000000u);
v___x_5745_ = lean_float_of_nat(v___x_5744_);
return v___x_5745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run(lean_object* v_pass_5746_, lean_object* v_a_5747_, lean_object* v_a_5748_, lean_object* v_a_5749_, lean_object* v_a_5750_, lean_object* v_a_5751_, lean_object* v_a_5752_, lean_object* v_a_5753_, lean_object* v_a_5754_, lean_object* v_a_5755_, lean_object* v_a_5756_, lean_object* v_a_5757_){
_start:
{
lean_object* v___x_5759_; lean_object* v_toApplicative_5760_; lean_object* v_toFunctor_5761_; lean_object* v_toSeq_5762_; lean_object* v_toSeqLeft_5763_; lean_object* v_toSeqRight_5764_; lean_object* v___f_5765_; lean_object* v___f_5766_; lean_object* v___f_5767_; lean_object* v___f_5768_; lean_object* v___x_5769_; lean_object* v___f_5770_; lean_object* v___f_5771_; lean_object* v___f_5772_; lean_object* v___x_5773_; lean_object* v___x_5774_; lean_object* v___x_5775_; lean_object* v_toApplicative_5776_; lean_object* v___x_5778_; uint8_t v_isShared_5779_; uint8_t v_isSharedCheck_5919_; 
v___x_5759_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__3);
v_toApplicative_5760_ = lean_ctor_get(v___x_5759_, 0);
v_toFunctor_5761_ = lean_ctor_get(v_toApplicative_5760_, 0);
v_toSeq_5762_ = lean_ctor_get(v_toApplicative_5760_, 2);
v_toSeqLeft_5763_ = lean_ctor_get(v_toApplicative_5760_, 3);
v_toSeqRight_5764_ = lean_ctor_get(v_toApplicative_5760_, 4);
v___f_5765_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__4));
v___f_5766_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__5));
lean_inc_ref_n(v_toFunctor_5761_, 2);
v___f_5767_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_5767_, 0, v_toFunctor_5761_);
v___f_5768_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5768_, 0, v_toFunctor_5761_);
v___x_5769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5769_, 0, v___f_5767_);
lean_ctor_set(v___x_5769_, 1, v___f_5768_);
lean_inc(v_toSeqRight_5764_);
v___f_5770_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5770_, 0, v_toSeqRight_5764_);
lean_inc(v_toSeqLeft_5763_);
v___f_5771_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_5771_, 0, v_toSeqLeft_5763_);
lean_inc(v_toSeq_5762_);
v___f_5772_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5772_, 0, v_toSeq_5762_);
v___x_5773_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5773_, 0, v___x_5769_);
lean_ctor_set(v___x_5773_, 1, v___f_5765_);
lean_ctor_set(v___x_5773_, 2, v___f_5772_);
lean_ctor_set(v___x_5773_, 3, v___f_5771_);
lean_ctor_set(v___x_5773_, 4, v___f_5770_);
v___x_5774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5774_, 0, v___x_5773_);
lean_ctor_set(v___x_5774_, 1, v___f_5766_);
v___x_5775_ = l_StateRefT_x27_instMonad___redArg(v___x_5774_);
v_toApplicative_5776_ = lean_ctor_get(v___x_5775_, 0);
v_isSharedCheck_5919_ = !lean_is_exclusive(v___x_5775_);
if (v_isSharedCheck_5919_ == 0)
{
lean_object* v_unused_5920_; 
v_unused_5920_ = lean_ctor_get(v___x_5775_, 1);
lean_dec(v_unused_5920_);
v___x_5778_ = v___x_5775_;
v_isShared_5779_ = v_isSharedCheck_5919_;
goto v_resetjp_5777_;
}
else
{
lean_inc(v_toApplicative_5776_);
lean_dec(v___x_5775_);
v___x_5778_ = lean_box(0);
v_isShared_5779_ = v_isSharedCheck_5919_;
goto v_resetjp_5777_;
}
v_resetjp_5777_:
{
lean_object* v_toFunctor_5780_; lean_object* v_toSeq_5781_; lean_object* v_toSeqLeft_5782_; lean_object* v_toSeqRight_5783_; lean_object* v___x_5785_; uint8_t v_isShared_5786_; uint8_t v_isSharedCheck_5917_; 
v_toFunctor_5780_ = lean_ctor_get(v_toApplicative_5776_, 0);
v_toSeq_5781_ = lean_ctor_get(v_toApplicative_5776_, 2);
v_toSeqLeft_5782_ = lean_ctor_get(v_toApplicative_5776_, 3);
v_toSeqRight_5783_ = lean_ctor_get(v_toApplicative_5776_, 4);
v_isSharedCheck_5917_ = !lean_is_exclusive(v_toApplicative_5776_);
if (v_isSharedCheck_5917_ == 0)
{
lean_object* v_unused_5918_; 
v_unused_5918_ = lean_ctor_get(v_toApplicative_5776_, 1);
lean_dec(v_unused_5918_);
v___x_5785_ = v_toApplicative_5776_;
v_isShared_5786_ = v_isSharedCheck_5917_;
goto v_resetjp_5784_;
}
else
{
lean_inc(v_toSeqRight_5783_);
lean_inc(v_toSeqLeft_5782_);
lean_inc(v_toSeq_5781_);
lean_inc(v_toFunctor_5780_);
lean_dec(v_toApplicative_5776_);
v___x_5785_ = lean_box(0);
v_isShared_5786_ = v_isSharedCheck_5917_;
goto v_resetjp_5784_;
}
v_resetjp_5784_:
{
lean_object* v___f_5787_; lean_object* v___f_5788_; lean_object* v___f_5789_; lean_object* v___f_5790_; lean_object* v___x_5791_; lean_object* v___f_5792_; lean_object* v___f_5793_; lean_object* v___f_5794_; lean_object* v___x_5796_; 
v___f_5787_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__6));
v___f_5788_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_withGrindGoal___redArg___closed__7));
lean_inc_ref(v_toFunctor_5780_);
v___f_5789_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_5789_, 0, v_toFunctor_5780_);
v___f_5790_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5790_, 0, v_toFunctor_5780_);
v___x_5791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5791_, 0, v___f_5789_);
lean_ctor_set(v___x_5791_, 1, v___f_5790_);
v___f_5792_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5792_, 0, v_toSeqRight_5783_);
v___f_5793_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_5793_, 0, v_toSeqLeft_5782_);
v___f_5794_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5794_, 0, v_toSeq_5781_);
if (v_isShared_5786_ == 0)
{
lean_ctor_set(v___x_5785_, 4, v___f_5792_);
lean_ctor_set(v___x_5785_, 3, v___f_5793_);
lean_ctor_set(v___x_5785_, 2, v___f_5794_);
lean_ctor_set(v___x_5785_, 1, v___f_5787_);
lean_ctor_set(v___x_5785_, 0, v___x_5791_);
v___x_5796_ = v___x_5785_;
goto v_reusejp_5795_;
}
else
{
lean_object* v_reuseFailAlloc_5916_; 
v_reuseFailAlloc_5916_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5916_, 0, v___x_5791_);
lean_ctor_set(v_reuseFailAlloc_5916_, 1, v___f_5787_);
lean_ctor_set(v_reuseFailAlloc_5916_, 2, v___f_5794_);
lean_ctor_set(v_reuseFailAlloc_5916_, 3, v___f_5793_);
lean_ctor_set(v_reuseFailAlloc_5916_, 4, v___f_5792_);
v___x_5796_ = v_reuseFailAlloc_5916_;
goto v_reusejp_5795_;
}
v_reusejp_5795_:
{
lean_object* v___x_5798_; 
if (v_isShared_5779_ == 0)
{
lean_ctor_set(v___x_5778_, 1, v___f_5788_);
lean_ctor_set(v___x_5778_, 0, v___x_5796_);
v___x_5798_ = v___x_5778_;
goto v_reusejp_5797_;
}
else
{
lean_object* v_reuseFailAlloc_5915_; 
v_reuseFailAlloc_5915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5915_, 0, v___x_5796_);
lean_ctor_set(v_reuseFailAlloc_5915_, 1, v___f_5788_);
v___x_5798_ = v_reuseFailAlloc_5915_;
goto v_reusejp_5797_;
}
v_reusejp_5797_:
{
lean_object* v___x_5799_; lean_object* v___x_5800_; lean_object* v___x_5801_; lean_object* v___x_5802_; lean_object* v___x_5803_; lean_object* v___x_5804_; lean_object* v___x_5805_; lean_object* v___x_5806_; lean_object* v___x_5807_; lean_object* v_toMonadRef_5808_; lean_object* v___x_5809_; lean_object* v_name_5810_; lean_object* v_run_x27_5811_; lean_object* v___x_5813_; uint8_t v_isShared_5814_; uint8_t v_isSharedCheck_5914_; 
v___x_5799_ = l_StateRefT_x27_instMonad___redArg(v___x_5798_);
v___x_5800_ = l_ReaderT_instMonad___redArg(v___x_5799_);
v___x_5801_ = l_StateRefT_x27_instMonad___redArg(v___x_5800_);
v___x_5802_ = l_ReaderT_instMonad___redArg(v___x_5801_);
v___x_5803_ = l_ReaderT_instMonad___redArg(v___x_5802_);
v___x_5804_ = l_StateRefT_x27_instMonad___redArg(v___x_5803_);
v___x_5805_ = l_ReaderT_instMonad___redArg(v___x_5804_);
v___x_5806_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__10);
v___x_5807_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__21);
v_toMonadRef_5808_ = lean_ctor_get(v___x_5807_, 0);
v___x_5809_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__11, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__11_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__11);
v_name_5810_ = lean_ctor_get(v_pass_5746_, 0);
v_run_x27_5811_ = lean_ctor_get(v_pass_5746_, 1);
v_isSharedCheck_5914_ = !lean_is_exclusive(v_pass_5746_);
if (v_isSharedCheck_5914_ == 0)
{
v___x_5813_ = v_pass_5746_;
v_isShared_5814_ = v_isSharedCheck_5914_;
goto v_resetjp_5812_;
}
else
{
lean_inc(v_run_x27_5811_);
lean_inc(v_name_5810_);
lean_dec(v_pass_5746_);
v___x_5813_ = lean_box(0);
v_isShared_5814_ = v_isSharedCheck_5914_;
goto v_resetjp_5812_;
}
v_resetjp_5812_:
{
lean_object* v___x_5815_; lean_object* v_toCold_5816_; lean_object* v_options_5817_; uint8_t v_hasTrace_5818_; 
v___x_5815_ = l_Lean_KVMap_instValueBool;
v_toCold_5816_ = lean_ctor_get(v_a_5756_, 0);
v_options_5817_ = lean_ctor_get(v_toCold_5816_, 2);
v_hasTrace_5818_ = lean_ctor_get_uint8(v_options_5817_, sizeof(void*)*1);
if (v_hasTrace_5818_ == 0)
{
lean_object* v___x_5819_; 
lean_del_object(v___x_5813_);
lean_dec(v_name_5810_);
lean_dec_ref(v___x_5805_);
lean_inc(v_a_5757_);
lean_inc_ref(v_a_5756_);
lean_inc(v_a_5755_);
lean_inc_ref(v_a_5754_);
lean_inc(v_a_5753_);
lean_inc_ref(v_a_5752_);
lean_inc(v_a_5751_);
lean_inc_ref(v_a_5750_);
lean_inc(v_a_5749_);
lean_inc(v_a_5748_);
lean_inc_ref(v_a_5747_);
v___x_5819_ = lean_apply_12(v_run_x27_5811_, v_a_5747_, v_a_5748_, v_a_5749_, v_a_5750_, v_a_5751_, v_a_5752_, v_a_5753_, v_a_5754_, v_a_5755_, v_a_5756_, v_a_5757_, lean_box(0));
return v___x_5819_;
}
else
{
lean_object* v_inheritedTraceOptions_5820_; lean_object* v___f_5821_; lean_object* v___f_5822_; lean_object* v___f_5823_; lean_object* v___x_5824_; lean_object* v___x_5825_; lean_object* v___x_5826_; uint8_t v___x_5827_; lean_object* v___y_5829_; lean_object* v___y_5830_; lean_object* v_a_5831_; lean_object* v___y_5847_; lean_object* v___y_5848_; lean_object* v_a_5849_; 
v_inheritedTraceOptions_5820_ = lean_ctor_get(v_toCold_5816_, 11);
v___f_5821_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___boxed), 14, 1);
lean_closure_set(v___f_5821_, 0, v_name_5810_);
v___f_5822_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__35);
v___f_5823_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__12));
v___x_5824_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_5825_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__1));
v___x_5826_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_5827_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5820_, v_options_5817_, v___x_5826_);
if (v___x_5827_ == 0)
{
lean_object* v___x_5910_; lean_object* v___x_5911_; uint8_t v___x_5912_; 
v___x_5910_ = l_Lean_trace_profiler;
v___x_5911_ = l_Lean_Option_get___redArg(v___x_5815_, v_options_5817_, v___x_5910_);
v___x_5912_ = lean_unbox(v___x_5911_);
lean_dec(v___x_5911_);
if (v___x_5912_ == 0)
{
lean_object* v___x_5913_; 
lean_dec_ref(v___f_5821_);
lean_del_object(v___x_5813_);
lean_dec_ref(v___x_5805_);
lean_inc(v_a_5757_);
lean_inc_ref(v_a_5756_);
lean_inc(v_a_5755_);
lean_inc_ref(v_a_5754_);
lean_inc(v_a_5753_);
lean_inc_ref(v_a_5752_);
lean_inc(v_a_5751_);
lean_inc_ref(v_a_5750_);
lean_inc(v_a_5749_);
lean_inc(v_a_5748_);
lean_inc_ref(v_a_5747_);
v___x_5913_ = lean_apply_12(v_run_x27_5811_, v_a_5747_, v_a_5748_, v_a_5749_, v_a_5750_, v_a_5751_, v_a_5752_, v_a_5753_, v_a_5754_, v_a_5755_, v_a_5756_, v_a_5757_, lean_box(0));
return v___x_5913_;
}
else
{
goto v___jp_5859_;
}
}
else
{
goto v___jp_5859_;
}
v___jp_5828_:
{
lean_object* v___x_5832_; double v___x_5833_; double v___x_5834_; double v___x_5835_; double v___x_5836_; double v___x_5837_; lean_object* v___x_5838_; lean_object* v___x_5839_; lean_object* v___x_5841_; 
v___x_5832_ = lean_io_mono_nanos_now();
v___x_5833_ = lean_float_of_nat(v___y_5830_);
lean_dec(v___y_5830_);
v___x_5834_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__13, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__13_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__13);
v___x_5835_ = lean_float_div(v___x_5833_, v___x_5834_);
v___x_5836_ = lean_float_of_nat(v___x_5832_);
lean_dec(v___x_5832_);
v___x_5837_ = lean_float_div(v___x_5836_, v___x_5834_);
v___x_5838_ = lean_box_float(v___x_5835_);
v___x_5839_ = lean_box_float(v___x_5837_);
if (v_isShared_5814_ == 0)
{
lean_ctor_set(v___x_5813_, 1, v___x_5839_);
lean_ctor_set(v___x_5813_, 0, v___x_5838_);
v___x_5841_ = v___x_5813_;
goto v_reusejp_5840_;
}
else
{
lean_object* v_reuseFailAlloc_5845_; 
v_reuseFailAlloc_5845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5845_, 0, v___x_5838_);
lean_ctor_set(v_reuseFailAlloc_5845_, 1, v___x_5839_);
v___x_5841_ = v_reuseFailAlloc_5845_;
goto v_reusejp_5840_;
}
v_reusejp_5840_:
{
lean_object* v___x_5842_; lean_object* v___x_28875__overap_5843_; lean_object* v___x_5844_; 
v___x_5842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5842_, 0, v_a_5831_);
lean_ctor_set(v___x_5842_, 1, v___x_5841_);
lean_inc_ref(v_toMonadRef_5808_);
v___x_28875__overap_5843_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback(lean_box(0), lean_box(0), v___x_5805_, v___x_5806_, v_toMonadRef_5808_, v___f_5822_, lean_box(0), v___x_5809_, v___f_5823_, v___x_5824_, v_hasTrace_5818_, v___x_5825_, v_options_5817_, v___x_5827_, v___y_5829_, v___f_5821_, v___x_5842_);
lean_inc(v_a_5757_);
lean_inc_ref(v_a_5756_);
lean_inc(v_a_5755_);
lean_inc_ref(v_a_5754_);
lean_inc(v_a_5753_);
lean_inc_ref(v_a_5752_);
lean_inc(v_a_5751_);
lean_inc_ref(v_a_5750_);
lean_inc(v_a_5749_);
lean_inc(v_a_5748_);
lean_inc_ref(v_a_5747_);
v___x_5844_ = lean_apply_12(v___x_28875__overap_5843_, v_a_5747_, v_a_5748_, v_a_5749_, v_a_5750_, v_a_5751_, v_a_5752_, v_a_5753_, v_a_5754_, v_a_5755_, v_a_5756_, v_a_5757_, lean_box(0));
return v___x_5844_;
}
}
v___jp_5846_:
{
lean_object* v___x_5850_; double v___x_5851_; double v___x_5852_; lean_object* v___x_5853_; lean_object* v___x_5854_; lean_object* v___x_5855_; lean_object* v___x_5856_; lean_object* v___x_28896__overap_5857_; lean_object* v___x_5858_; 
v___x_5850_ = lean_io_get_num_heartbeats();
v___x_5851_ = lean_float_of_nat(v___y_5847_);
lean_dec(v___y_5847_);
v___x_5852_ = lean_float_of_nat(v___x_5850_);
lean_dec(v___x_5850_);
v___x_5853_ = lean_box_float(v___x_5851_);
v___x_5854_ = lean_box_float(v___x_5852_);
v___x_5855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5855_, 0, v___x_5853_);
lean_ctor_set(v___x_5855_, 1, v___x_5854_);
v___x_5856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5856_, 0, v_a_5849_);
lean_ctor_set(v___x_5856_, 1, v___x_5855_);
lean_inc_ref(v_toMonadRef_5808_);
v___x_28896__overap_5857_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback(lean_box(0), lean_box(0), v___x_5805_, v___x_5806_, v_toMonadRef_5808_, v___f_5822_, lean_box(0), v___x_5809_, v___f_5823_, v___x_5824_, v_hasTrace_5818_, v___x_5825_, v_options_5817_, v___x_5827_, v___y_5848_, v___f_5821_, v___x_5856_);
lean_inc(v_a_5757_);
lean_inc_ref(v_a_5756_);
lean_inc(v_a_5755_);
lean_inc_ref(v_a_5754_);
lean_inc(v_a_5753_);
lean_inc_ref(v_a_5752_);
lean_inc(v_a_5751_);
lean_inc_ref(v_a_5750_);
lean_inc(v_a_5749_);
lean_inc(v_a_5748_);
lean_inc_ref(v_a_5747_);
v___x_5858_ = lean_apply_12(v___x_28896__overap_5857_, v_a_5747_, v_a_5748_, v_a_5749_, v_a_5750_, v_a_5751_, v_a_5752_, v_a_5753_, v_a_5754_, v_a_5755_, v_a_5756_, v_a_5757_, lean_box(0));
return v___x_5858_;
}
v___jp_5859_:
{
lean_object* v___x_28853__overap_5860_; lean_object* v___x_5861_; 
lean_inc_ref(v___x_5805_);
v___x_28853__overap_5860_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces(lean_box(0), v___x_5805_, v___x_5806_);
lean_inc(v_a_5757_);
lean_inc_ref(v_a_5756_);
lean_inc(v_a_5755_);
lean_inc_ref(v_a_5754_);
lean_inc(v_a_5753_);
lean_inc_ref(v_a_5752_);
lean_inc(v_a_5751_);
lean_inc_ref(v_a_5750_);
lean_inc(v_a_5749_);
lean_inc(v_a_5748_);
lean_inc_ref(v_a_5747_);
v___x_5861_ = lean_apply_12(v___x_28853__overap_5860_, v_a_5747_, v_a_5748_, v_a_5749_, v_a_5750_, v_a_5751_, v_a_5752_, v_a_5753_, v_a_5754_, v_a_5755_, v_a_5756_, v_a_5757_, lean_box(0));
if (lean_obj_tag(v___x_5861_) == 0)
{
lean_object* v_a_5862_; lean_object* v___x_5863_; lean_object* v___x_5864_; uint8_t v___x_5865_; 
v_a_5862_ = lean_ctor_get(v___x_5861_, 0);
lean_inc(v_a_5862_);
lean_dec_ref_known(v___x_5861_, 1);
v___x_5863_ = l_Lean_trace_profiler_useHeartbeats;
v___x_5864_ = l_Lean_Option_get___redArg(v___x_5815_, v_options_5817_, v___x_5863_);
v___x_5865_ = lean_unbox(v___x_5864_);
lean_dec(v___x_5864_);
if (v___x_5865_ == 0)
{
lean_object* v___x_5866_; lean_object* v___x_5867_; 
v___x_5866_ = lean_io_mono_nanos_now();
lean_inc(v_a_5757_);
lean_inc_ref(v_a_5756_);
lean_inc(v_a_5755_);
lean_inc_ref(v_a_5754_);
lean_inc(v_a_5753_);
lean_inc_ref(v_a_5752_);
lean_inc(v_a_5751_);
lean_inc_ref(v_a_5750_);
lean_inc(v_a_5749_);
lean_inc(v_a_5748_);
lean_inc_ref(v_a_5747_);
v___x_5867_ = lean_apply_12(v_run_x27_5811_, v_a_5747_, v_a_5748_, v_a_5749_, v_a_5750_, v_a_5751_, v_a_5752_, v_a_5753_, v_a_5754_, v_a_5755_, v_a_5756_, v_a_5757_, lean_box(0));
if (lean_obj_tag(v___x_5867_) == 0)
{
lean_object* v_a_5868_; lean_object* v___x_5870_; uint8_t v_isShared_5871_; uint8_t v_isSharedCheck_5875_; 
v_a_5868_ = lean_ctor_get(v___x_5867_, 0);
v_isSharedCheck_5875_ = !lean_is_exclusive(v___x_5867_);
if (v_isSharedCheck_5875_ == 0)
{
v___x_5870_ = v___x_5867_;
v_isShared_5871_ = v_isSharedCheck_5875_;
goto v_resetjp_5869_;
}
else
{
lean_inc(v_a_5868_);
lean_dec(v___x_5867_);
v___x_5870_ = lean_box(0);
v_isShared_5871_ = v_isSharedCheck_5875_;
goto v_resetjp_5869_;
}
v_resetjp_5869_:
{
lean_object* v___x_5873_; 
if (v_isShared_5871_ == 0)
{
lean_ctor_set_tag(v___x_5870_, 1);
v___x_5873_ = v___x_5870_;
goto v_reusejp_5872_;
}
else
{
lean_object* v_reuseFailAlloc_5874_; 
v_reuseFailAlloc_5874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5874_, 0, v_a_5868_);
v___x_5873_ = v_reuseFailAlloc_5874_;
goto v_reusejp_5872_;
}
v_reusejp_5872_:
{
v___y_5829_ = v_a_5862_;
v___y_5830_ = v___x_5866_;
v_a_5831_ = v___x_5873_;
goto v___jp_5828_;
}
}
}
else
{
lean_object* v_a_5876_; lean_object* v___x_5878_; uint8_t v_isShared_5879_; uint8_t v_isSharedCheck_5883_; 
v_a_5876_ = lean_ctor_get(v___x_5867_, 0);
v_isSharedCheck_5883_ = !lean_is_exclusive(v___x_5867_);
if (v_isSharedCheck_5883_ == 0)
{
v___x_5878_ = v___x_5867_;
v_isShared_5879_ = v_isSharedCheck_5883_;
goto v_resetjp_5877_;
}
else
{
lean_inc(v_a_5876_);
lean_dec(v___x_5867_);
v___x_5878_ = lean_box(0);
v_isShared_5879_ = v_isSharedCheck_5883_;
goto v_resetjp_5877_;
}
v_resetjp_5877_:
{
lean_object* v___x_5881_; 
if (v_isShared_5879_ == 0)
{
lean_ctor_set_tag(v___x_5878_, 0);
v___x_5881_ = v___x_5878_;
goto v_reusejp_5880_;
}
else
{
lean_object* v_reuseFailAlloc_5882_; 
v_reuseFailAlloc_5882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5882_, 0, v_a_5876_);
v___x_5881_ = v_reuseFailAlloc_5882_;
goto v_reusejp_5880_;
}
v_reusejp_5880_:
{
v___y_5829_ = v_a_5862_;
v___y_5830_ = v___x_5866_;
v_a_5831_ = v___x_5881_;
goto v___jp_5828_;
}
}
}
}
else
{
lean_object* v___x_5884_; lean_object* v___x_5885_; 
lean_del_object(v___x_5813_);
v___x_5884_ = lean_io_get_num_heartbeats();
lean_inc(v_a_5757_);
lean_inc_ref(v_a_5756_);
lean_inc(v_a_5755_);
lean_inc_ref(v_a_5754_);
lean_inc(v_a_5753_);
lean_inc_ref(v_a_5752_);
lean_inc(v_a_5751_);
lean_inc_ref(v_a_5750_);
lean_inc(v_a_5749_);
lean_inc(v_a_5748_);
lean_inc_ref(v_a_5747_);
v___x_5885_ = lean_apply_12(v_run_x27_5811_, v_a_5747_, v_a_5748_, v_a_5749_, v_a_5750_, v_a_5751_, v_a_5752_, v_a_5753_, v_a_5754_, v_a_5755_, v_a_5756_, v_a_5757_, lean_box(0));
if (lean_obj_tag(v___x_5885_) == 0)
{
lean_object* v_a_5886_; lean_object* v___x_5888_; uint8_t v_isShared_5889_; uint8_t v_isSharedCheck_5893_; 
v_a_5886_ = lean_ctor_get(v___x_5885_, 0);
v_isSharedCheck_5893_ = !lean_is_exclusive(v___x_5885_);
if (v_isSharedCheck_5893_ == 0)
{
v___x_5888_ = v___x_5885_;
v_isShared_5889_ = v_isSharedCheck_5893_;
goto v_resetjp_5887_;
}
else
{
lean_inc(v_a_5886_);
lean_dec(v___x_5885_);
v___x_5888_ = lean_box(0);
v_isShared_5889_ = v_isSharedCheck_5893_;
goto v_resetjp_5887_;
}
v_resetjp_5887_:
{
lean_object* v___x_5891_; 
if (v_isShared_5889_ == 0)
{
lean_ctor_set_tag(v___x_5888_, 1);
v___x_5891_ = v___x_5888_;
goto v_reusejp_5890_;
}
else
{
lean_object* v_reuseFailAlloc_5892_; 
v_reuseFailAlloc_5892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5892_, 0, v_a_5886_);
v___x_5891_ = v_reuseFailAlloc_5892_;
goto v_reusejp_5890_;
}
v_reusejp_5890_:
{
v___y_5847_ = v___x_5884_;
v___y_5848_ = v_a_5862_;
v_a_5849_ = v___x_5891_;
goto v___jp_5846_;
}
}
}
else
{
lean_object* v_a_5894_; lean_object* v___x_5896_; uint8_t v_isShared_5897_; uint8_t v_isSharedCheck_5901_; 
v_a_5894_ = lean_ctor_get(v___x_5885_, 0);
v_isSharedCheck_5901_ = !lean_is_exclusive(v___x_5885_);
if (v_isSharedCheck_5901_ == 0)
{
v___x_5896_ = v___x_5885_;
v_isShared_5897_ = v_isSharedCheck_5901_;
goto v_resetjp_5895_;
}
else
{
lean_inc(v_a_5894_);
lean_dec(v___x_5885_);
v___x_5896_ = lean_box(0);
v_isShared_5897_ = v_isSharedCheck_5901_;
goto v_resetjp_5895_;
}
v_resetjp_5895_:
{
lean_object* v___x_5899_; 
if (v_isShared_5897_ == 0)
{
lean_ctor_set_tag(v___x_5896_, 0);
v___x_5899_ = v___x_5896_;
goto v_reusejp_5898_;
}
else
{
lean_object* v_reuseFailAlloc_5900_; 
v_reuseFailAlloc_5900_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5900_, 0, v_a_5894_);
v___x_5899_ = v_reuseFailAlloc_5900_;
goto v_reusejp_5898_;
}
v_reusejp_5898_:
{
v___y_5847_ = v___x_5884_;
v___y_5848_ = v_a_5862_;
v_a_5849_ = v___x_5899_;
goto v___jp_5846_;
}
}
}
}
}
else
{
lean_object* v_a_5902_; lean_object* v___x_5904_; uint8_t v_isShared_5905_; uint8_t v_isSharedCheck_5909_; 
lean_dec_ref(v___f_5821_);
lean_del_object(v___x_5813_);
lean_dec_ref(v_run_x27_5811_);
lean_dec_ref(v___x_5805_);
v_a_5902_ = lean_ctor_get(v___x_5861_, 0);
v_isSharedCheck_5909_ = !lean_is_exclusive(v___x_5861_);
if (v_isSharedCheck_5909_ == 0)
{
v___x_5904_ = v___x_5861_;
v_isShared_5905_ = v_isSharedCheck_5909_;
goto v_resetjp_5903_;
}
else
{
lean_inc(v_a_5902_);
lean_dec(v___x_5861_);
v___x_5904_ = lean_box(0);
v_isShared_5905_ = v_isSharedCheck_5909_;
goto v_resetjp_5903_;
}
v_resetjp_5903_:
{
lean_object* v___x_5907_; 
if (v_isShared_5905_ == 0)
{
v___x_5907_ = v___x_5904_;
goto v_reusejp_5906_;
}
else
{
lean_object* v_reuseFailAlloc_5908_; 
v_reuseFailAlloc_5908_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5908_, 0, v_a_5902_);
v___x_5907_ = v_reuseFailAlloc_5908_;
goto v_reusejp_5906_;
}
v_reusejp_5906_:
{
return v___x_5907_;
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
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___boxed(lean_object* v_pass_5921_, lean_object* v_a_5922_, lean_object* v_a_5923_, lean_object* v_a_5924_, lean_object* v_a_5925_, lean_object* v_a_5926_, lean_object* v_a_5927_, lean_object* v_a_5928_, lean_object* v_a_5929_, lean_object* v_a_5930_, lean_object* v_a_5931_, lean_object* v_a_5932_, lean_object* v_a_5933_){
_start:
{
lean_object* v_res_5934_; 
v_res_5934_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run(v_pass_5921_, v_a_5922_, v_a_5923_, v_a_5924_, v_a_5925_, v_a_5926_, v_a_5927_, v_a_5928_, v_a_5929_, v_a_5930_, v_a_5931_, v_a_5932_);
lean_dec(v_a_5932_);
lean_dec_ref(v_a_5931_);
lean_dec(v_a_5930_);
lean_dec_ref(v_a_5929_);
lean_dec(v_a_5928_);
lean_dec_ref(v_a_5927_);
lean_dec(v_a_5926_);
lean_dec_ref(v_a_5925_);
lean_dec(v_a_5924_);
lean_dec(v_a_5923_);
lean_dec_ref(v_a_5922_);
return v_res_5934_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_5935_; lean_object* v___x_5936_; lean_object* v___x_5937_; 
v___x_5935_ = lean_unsigned_to_nat(32u);
v___x_5936_ = lean_mk_empty_array_with_capacity(v___x_5935_);
v___x_5937_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5937_, 0, v___x_5936_);
return v___x_5937_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_5938_; lean_object* v___x_5939_; lean_object* v___x_5940_; lean_object* v___x_5941_; lean_object* v___x_5942_; lean_object* v___x_5943_; 
v___x_5938_ = ((size_t)5ULL);
v___x_5939_ = lean_unsigned_to_nat(0u);
v___x_5940_ = lean_unsigned_to_nat(32u);
v___x_5941_ = lean_mk_empty_array_with_capacity(v___x_5940_);
v___x_5942_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__0);
v___x_5943_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_5943_, 0, v___x_5942_);
lean_ctor_set(v___x_5943_, 1, v___x_5941_);
lean_ctor_set(v___x_5943_, 2, v___x_5939_);
lean_ctor_set(v___x_5943_, 3, v___x_5939_);
lean_ctor_set_usize(v___x_5943_, 4, v___x_5938_);
return v___x_5943_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg(lean_object* v___y_5944_){
_start:
{
lean_object* v___x_5946_; lean_object* v_traceState_5947_; lean_object* v_traces_5948_; lean_object* v___x_5949_; lean_object* v_traceState_5950_; lean_object* v_env_5951_; lean_object* v_nextMacroScope_5952_; lean_object* v_ngen_5953_; lean_object* v_auxDeclNGen_5954_; lean_object* v_cache_5955_; lean_object* v_recordedDeps_5956_; lean_object* v_messages_5957_; lean_object* v_infoState_5958_; lean_object* v_snapshotTasks_5959_; lean_object* v___x_5961_; uint8_t v_isShared_5962_; uint8_t v_isSharedCheck_5978_; 
v___x_5946_ = lean_st_ref_get(v___y_5944_);
v_traceState_5947_ = lean_ctor_get(v___x_5946_, 4);
lean_inc_ref(v_traceState_5947_);
lean_dec(v___x_5946_);
v_traces_5948_ = lean_ctor_get(v_traceState_5947_, 0);
lean_inc_ref(v_traces_5948_);
lean_dec_ref(v_traceState_5947_);
v___x_5949_ = lean_st_ref_take(v___y_5944_);
v_traceState_5950_ = lean_ctor_get(v___x_5949_, 4);
v_env_5951_ = lean_ctor_get(v___x_5949_, 0);
v_nextMacroScope_5952_ = lean_ctor_get(v___x_5949_, 1);
v_ngen_5953_ = lean_ctor_get(v___x_5949_, 2);
v_auxDeclNGen_5954_ = lean_ctor_get(v___x_5949_, 3);
v_cache_5955_ = lean_ctor_get(v___x_5949_, 5);
v_recordedDeps_5956_ = lean_ctor_get(v___x_5949_, 6);
v_messages_5957_ = lean_ctor_get(v___x_5949_, 7);
v_infoState_5958_ = lean_ctor_get(v___x_5949_, 8);
v_snapshotTasks_5959_ = lean_ctor_get(v___x_5949_, 9);
v_isSharedCheck_5978_ = !lean_is_exclusive(v___x_5949_);
if (v_isSharedCheck_5978_ == 0)
{
v___x_5961_ = v___x_5949_;
v_isShared_5962_ = v_isSharedCheck_5978_;
goto v_resetjp_5960_;
}
else
{
lean_inc(v_snapshotTasks_5959_);
lean_inc(v_infoState_5958_);
lean_inc(v_messages_5957_);
lean_inc(v_recordedDeps_5956_);
lean_inc(v_cache_5955_);
lean_inc(v_traceState_5950_);
lean_inc(v_auxDeclNGen_5954_);
lean_inc(v_ngen_5953_);
lean_inc(v_nextMacroScope_5952_);
lean_inc(v_env_5951_);
lean_dec(v___x_5949_);
v___x_5961_ = lean_box(0);
v_isShared_5962_ = v_isSharedCheck_5978_;
goto v_resetjp_5960_;
}
v_resetjp_5960_:
{
uint64_t v_tid_5963_; lean_object* v___x_5965_; uint8_t v_isShared_5966_; uint8_t v_isSharedCheck_5976_; 
v_tid_5963_ = lean_ctor_get_uint64(v_traceState_5950_, sizeof(void*)*1);
v_isSharedCheck_5976_ = !lean_is_exclusive(v_traceState_5950_);
if (v_isSharedCheck_5976_ == 0)
{
lean_object* v_unused_5977_; 
v_unused_5977_ = lean_ctor_get(v_traceState_5950_, 0);
lean_dec(v_unused_5977_);
v___x_5965_ = v_traceState_5950_;
v_isShared_5966_ = v_isSharedCheck_5976_;
goto v_resetjp_5964_;
}
else
{
lean_dec(v_traceState_5950_);
v___x_5965_ = lean_box(0);
v_isShared_5966_ = v_isSharedCheck_5976_;
goto v_resetjp_5964_;
}
v_resetjp_5964_:
{
lean_object* v___x_5967_; lean_object* v___x_5969_; 
v___x_5967_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___closed__1);
if (v_isShared_5966_ == 0)
{
lean_ctor_set(v___x_5965_, 0, v___x_5967_);
v___x_5969_ = v___x_5965_;
goto v_reusejp_5968_;
}
else
{
lean_object* v_reuseFailAlloc_5975_; 
v_reuseFailAlloc_5975_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5975_, 0, v___x_5967_);
lean_ctor_set_uint64(v_reuseFailAlloc_5975_, sizeof(void*)*1, v_tid_5963_);
v___x_5969_ = v_reuseFailAlloc_5975_;
goto v_reusejp_5968_;
}
v_reusejp_5968_:
{
lean_object* v___x_5971_; 
if (v_isShared_5962_ == 0)
{
lean_ctor_set(v___x_5961_, 4, v___x_5969_);
v___x_5971_ = v___x_5961_;
goto v_reusejp_5970_;
}
else
{
lean_object* v_reuseFailAlloc_5974_; 
v_reuseFailAlloc_5974_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5974_, 0, v_env_5951_);
lean_ctor_set(v_reuseFailAlloc_5974_, 1, v_nextMacroScope_5952_);
lean_ctor_set(v_reuseFailAlloc_5974_, 2, v_ngen_5953_);
lean_ctor_set(v_reuseFailAlloc_5974_, 3, v_auxDeclNGen_5954_);
lean_ctor_set(v_reuseFailAlloc_5974_, 4, v___x_5969_);
lean_ctor_set(v_reuseFailAlloc_5974_, 5, v_cache_5955_);
lean_ctor_set(v_reuseFailAlloc_5974_, 6, v_recordedDeps_5956_);
lean_ctor_set(v_reuseFailAlloc_5974_, 7, v_messages_5957_);
lean_ctor_set(v_reuseFailAlloc_5974_, 8, v_infoState_5958_);
lean_ctor_set(v_reuseFailAlloc_5974_, 9, v_snapshotTasks_5959_);
v___x_5971_ = v_reuseFailAlloc_5974_;
goto v_reusejp_5970_;
}
v_reusejp_5970_:
{
lean_object* v___x_5972_; lean_object* v___x_5973_; 
v___x_5972_ = lean_st_ref_put(v___y_5944_, v___x_5971_);
v___x_5973_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5973_, 0, v_traces_5948_);
return v___x_5973_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg___boxed(lean_object* v___y_5979_, lean_object* v___y_5980_){
_start:
{
lean_object* v_res_5981_; 
v_res_5981_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg(v___y_5979_);
lean_dec(v___y_5979_);
return v_res_5981_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1(lean_object* v___y_5982_, lean_object* v___y_5983_, lean_object* v___y_5984_, lean_object* v___y_5985_, lean_object* v___y_5986_, lean_object* v___y_5987_, lean_object* v___y_5988_, lean_object* v___y_5989_, lean_object* v___y_5990_, lean_object* v___y_5991_, lean_object* v___y_5992_){
_start:
{
lean_object* v___x_5994_; 
v___x_5994_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg(v___y_5992_);
return v___x_5994_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___boxed(lean_object* v___y_5995_, lean_object* v___y_5996_, lean_object* v___y_5997_, lean_object* v___y_5998_, lean_object* v___y_5999_, lean_object* v___y_6000_, lean_object* v___y_6001_, lean_object* v___y_6002_, lean_object* v___y_6003_, lean_object* v___y_6004_, lean_object* v___y_6005_, lean_object* v___y_6006_){
_start:
{
lean_object* v_res_6007_; 
v_res_6007_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1(v___y_5995_, v___y_5996_, v___y_5997_, v___y_5998_, v___y_5999_, v___y_6000_, v___y_6001_, v___y_6002_, v___y_6003_, v___y_6004_, v___y_6005_);
lean_dec(v___y_6005_);
lean_dec_ref(v___y_6004_);
lean_dec(v___y_6003_);
lean_dec_ref(v___y_6002_);
lean_dec(v___y_6001_);
lean_dec_ref(v___y_6000_);
lean_dec(v___y_5999_);
lean_dec_ref(v___y_5998_);
lean_dec(v___y_5997_);
lean_dec(v___y_5996_);
lean_dec_ref(v___y_5995_);
return v_res_6007_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2(lean_object* v_opts_6008_, lean_object* v_opt_6009_){
_start:
{
lean_object* v_name_6010_; lean_object* v_defValue_6011_; lean_object* v_map_6012_; lean_object* v___x_6013_; 
v_name_6010_ = lean_ctor_get(v_opt_6009_, 0);
v_defValue_6011_ = lean_ctor_get(v_opt_6009_, 1);
v_map_6012_ = lean_ctor_get(v_opts_6008_, 0);
v___x_6013_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_6012_, v_name_6010_);
if (lean_obj_tag(v___x_6013_) == 0)
{
uint8_t v___x_6014_; 
v___x_6014_ = lean_unbox(v_defValue_6011_);
return v___x_6014_;
}
else
{
lean_object* v_val_6015_; 
v_val_6015_ = lean_ctor_get(v___x_6013_, 0);
lean_inc(v_val_6015_);
lean_dec_ref_known(v___x_6013_, 1);
if (lean_obj_tag(v_val_6015_) == 1)
{
uint8_t v_v_6016_; 
v_v_6016_ = lean_ctor_get_uint8(v_val_6015_, 0);
lean_dec_ref_known(v_val_6015_, 0);
return v_v_6016_;
}
else
{
uint8_t v___x_6017_; 
lean_dec(v_val_6015_);
v___x_6017_ = lean_unbox(v_defValue_6011_);
return v___x_6017_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2___boxed(lean_object* v_opts_6018_, lean_object* v_opt_6019_){
_start:
{
uint8_t v_res_6020_; lean_object* v_r_6021_; 
v_res_6020_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2(v_opts_6018_, v_opt_6019_);
lean_dec_ref(v_opt_6019_);
lean_dec_ref(v_opts_6018_);
v_r_6021_ = lean_box(v_res_6020_);
return v_r_6021_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg(lean_object* v_cls_6022_, lean_object* v_msg_6023_, lean_object* v___y_6024_, lean_object* v___y_6025_, lean_object* v___y_6026_, lean_object* v___y_6027_){
_start:
{
lean_object* v_ref_6029_; lean_object* v___x_6030_; lean_object* v_a_6031_; lean_object* v___x_6033_; uint8_t v_isShared_6034_; uint8_t v_isSharedCheck_6076_; 
v_ref_6029_ = lean_ctor_get(v___y_6026_, 2);
v___x_6030_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0(v_msg_6023_, v___y_6024_, v___y_6025_, v___y_6026_, v___y_6027_);
v_a_6031_ = lean_ctor_get(v___x_6030_, 0);
v_isSharedCheck_6076_ = !lean_is_exclusive(v___x_6030_);
if (v_isSharedCheck_6076_ == 0)
{
v___x_6033_ = v___x_6030_;
v_isShared_6034_ = v_isSharedCheck_6076_;
goto v_resetjp_6032_;
}
else
{
lean_inc(v_a_6031_);
lean_dec(v___x_6030_);
v___x_6033_ = lean_box(0);
v_isShared_6034_ = v_isSharedCheck_6076_;
goto v_resetjp_6032_;
}
v_resetjp_6032_:
{
lean_object* v___x_6035_; lean_object* v_traceState_6036_; lean_object* v_env_6037_; lean_object* v_nextMacroScope_6038_; lean_object* v_ngen_6039_; lean_object* v_auxDeclNGen_6040_; lean_object* v_cache_6041_; lean_object* v_recordedDeps_6042_; lean_object* v_messages_6043_; lean_object* v_infoState_6044_; lean_object* v_snapshotTasks_6045_; lean_object* v___x_6047_; uint8_t v_isShared_6048_; uint8_t v_isSharedCheck_6075_; 
v___x_6035_ = lean_st_ref_take(v___y_6027_);
v_traceState_6036_ = lean_ctor_get(v___x_6035_, 4);
v_env_6037_ = lean_ctor_get(v___x_6035_, 0);
v_nextMacroScope_6038_ = lean_ctor_get(v___x_6035_, 1);
v_ngen_6039_ = lean_ctor_get(v___x_6035_, 2);
v_auxDeclNGen_6040_ = lean_ctor_get(v___x_6035_, 3);
v_cache_6041_ = lean_ctor_get(v___x_6035_, 5);
v_recordedDeps_6042_ = lean_ctor_get(v___x_6035_, 6);
v_messages_6043_ = lean_ctor_get(v___x_6035_, 7);
v_infoState_6044_ = lean_ctor_get(v___x_6035_, 8);
v_snapshotTasks_6045_ = lean_ctor_get(v___x_6035_, 9);
v_isSharedCheck_6075_ = !lean_is_exclusive(v___x_6035_);
if (v_isSharedCheck_6075_ == 0)
{
v___x_6047_ = v___x_6035_;
v_isShared_6048_ = v_isSharedCheck_6075_;
goto v_resetjp_6046_;
}
else
{
lean_inc(v_snapshotTasks_6045_);
lean_inc(v_infoState_6044_);
lean_inc(v_messages_6043_);
lean_inc(v_recordedDeps_6042_);
lean_inc(v_cache_6041_);
lean_inc(v_traceState_6036_);
lean_inc(v_auxDeclNGen_6040_);
lean_inc(v_ngen_6039_);
lean_inc(v_nextMacroScope_6038_);
lean_inc(v_env_6037_);
lean_dec(v___x_6035_);
v___x_6047_ = lean_box(0);
v_isShared_6048_ = v_isSharedCheck_6075_;
goto v_resetjp_6046_;
}
v_resetjp_6046_:
{
uint64_t v_tid_6049_; lean_object* v_traces_6050_; lean_object* v___x_6052_; uint8_t v_isShared_6053_; uint8_t v_isSharedCheck_6074_; 
v_tid_6049_ = lean_ctor_get_uint64(v_traceState_6036_, sizeof(void*)*1);
v_traces_6050_ = lean_ctor_get(v_traceState_6036_, 0);
v_isSharedCheck_6074_ = !lean_is_exclusive(v_traceState_6036_);
if (v_isSharedCheck_6074_ == 0)
{
v___x_6052_ = v_traceState_6036_;
v_isShared_6053_ = v_isSharedCheck_6074_;
goto v_resetjp_6051_;
}
else
{
lean_inc(v_traces_6050_);
lean_dec(v_traceState_6036_);
v___x_6052_ = lean_box(0);
v_isShared_6053_ = v_isSharedCheck_6074_;
goto v_resetjp_6051_;
}
v_resetjp_6051_:
{
lean_object* v___x_6054_; lean_object* v___x_6055_; double v___x_6056_; uint8_t v___x_6057_; lean_object* v___x_6058_; lean_object* v___x_6059_; lean_object* v___x_6060_; lean_object* v___x_6061_; lean_object* v___x_6062_; lean_object* v___x_6063_; lean_object* v___x_6065_; 
v___x_6054_ = lean_box(0);
v___x_6055_ = lean_box(0);
v___x_6056_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0);
v___x_6057_ = 0;
v___x_6058_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__1));
v___x_6059_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_6059_, 0, v_cls_6022_);
lean_ctor_set(v___x_6059_, 1, v___x_6055_);
lean_ctor_set(v___x_6059_, 2, v___x_6058_);
lean_ctor_set_float(v___x_6059_, sizeof(void*)*3, v___x_6056_);
lean_ctor_set_float(v___x_6059_, sizeof(void*)*3 + 8, v___x_6056_);
lean_ctor_set_uint8(v___x_6059_, sizeof(void*)*3 + 16, v___x_6057_);
v___x_6060_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__2));
v___x_6061_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_6061_, 0, v___x_6059_);
lean_ctor_set(v___x_6061_, 1, v_a_6031_);
lean_ctor_set(v___x_6061_, 2, v___x_6060_);
lean_inc(v_ref_6029_);
v___x_6062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6062_, 0, v_ref_6029_);
lean_ctor_set(v___x_6062_, 1, v___x_6061_);
v___x_6063_ = l_Lean_PersistentArray_push___redArg(v_traces_6050_, v___x_6062_);
if (v_isShared_6053_ == 0)
{
lean_ctor_set(v___x_6052_, 0, v___x_6063_);
v___x_6065_ = v___x_6052_;
goto v_reusejp_6064_;
}
else
{
lean_object* v_reuseFailAlloc_6073_; 
v_reuseFailAlloc_6073_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_6073_, 0, v___x_6063_);
lean_ctor_set_uint64(v_reuseFailAlloc_6073_, sizeof(void*)*1, v_tid_6049_);
v___x_6065_ = v_reuseFailAlloc_6073_;
goto v_reusejp_6064_;
}
v_reusejp_6064_:
{
lean_object* v___x_6067_; 
if (v_isShared_6048_ == 0)
{
lean_ctor_set(v___x_6047_, 4, v___x_6065_);
v___x_6067_ = v___x_6047_;
goto v_reusejp_6066_;
}
else
{
lean_object* v_reuseFailAlloc_6072_; 
v_reuseFailAlloc_6072_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6072_, 0, v_env_6037_);
lean_ctor_set(v_reuseFailAlloc_6072_, 1, v_nextMacroScope_6038_);
lean_ctor_set(v_reuseFailAlloc_6072_, 2, v_ngen_6039_);
lean_ctor_set(v_reuseFailAlloc_6072_, 3, v_auxDeclNGen_6040_);
lean_ctor_set(v_reuseFailAlloc_6072_, 4, v___x_6065_);
lean_ctor_set(v_reuseFailAlloc_6072_, 5, v_cache_6041_);
lean_ctor_set(v_reuseFailAlloc_6072_, 6, v_recordedDeps_6042_);
lean_ctor_set(v_reuseFailAlloc_6072_, 7, v_messages_6043_);
lean_ctor_set(v_reuseFailAlloc_6072_, 8, v_infoState_6044_);
lean_ctor_set(v_reuseFailAlloc_6072_, 9, v_snapshotTasks_6045_);
v___x_6067_ = v_reuseFailAlloc_6072_;
goto v_reusejp_6066_;
}
v_reusejp_6066_:
{
lean_object* v___x_6068_; lean_object* v___x_6070_; 
v___x_6068_ = lean_st_ref_put(v___y_6027_, v___x_6067_);
if (v_isShared_6034_ == 0)
{
lean_ctor_set(v___x_6033_, 0, v___x_6054_);
v___x_6070_ = v___x_6033_;
goto v_reusejp_6069_;
}
else
{
lean_object* v_reuseFailAlloc_6071_; 
v_reuseFailAlloc_6071_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6071_, 0, v___x_6054_);
v___x_6070_ = v_reuseFailAlloc_6071_;
goto v_reusejp_6069_;
}
v_reusejp_6069_:
{
return v___x_6070_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg___boxed(lean_object* v_cls_6077_, lean_object* v_msg_6078_, lean_object* v___y_6079_, lean_object* v___y_6080_, lean_object* v___y_6081_, lean_object* v___y_6082_, lean_object* v___y_6083_){
_start:
{
lean_object* v_res_6084_; 
v_res_6084_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg(v_cls_6077_, v_msg_6078_, v___y_6079_, v___y_6080_, v___y_6081_, v___y_6082_);
lean_dec(v___y_6082_);
lean_dec_ref(v___y_6081_);
lean_dec(v___y_6080_);
lean_dec_ref(v___y_6079_);
return v_res_6084_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__5(lean_object* v_e_6085_){
_start:
{
if (lean_obj_tag(v_e_6085_) == 0)
{
uint8_t v___x_6086_; 
v___x_6086_ = 2;
return v___x_6086_;
}
else
{
lean_object* v_a_6087_; uint8_t v___x_6088_; 
v_a_6087_ = lean_ctor_get(v_e_6085_, 0);
v___x_6088_ = lean_unbox(v_a_6087_);
if (v___x_6088_ == 0)
{
uint8_t v___x_6089_; 
v___x_6089_ = 1;
return v___x_6089_;
}
else
{
uint8_t v___x_6090_; 
v___x_6090_ = 0;
return v___x_6090_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__5___boxed(lean_object* v_e_6091_){
_start:
{
uint8_t v_res_6092_; lean_object* v_r_6093_; 
v_res_6092_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__5(v_e_6091_);
lean_dec_ref(v_e_6091_);
v_r_6093_ = lean_box(v_res_6092_);
return v_r_6093_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___redArg(lean_object* v_x_6094_){
_start:
{
if (lean_obj_tag(v_x_6094_) == 0)
{
lean_object* v_a_6096_; lean_object* v___x_6098_; uint8_t v_isShared_6099_; uint8_t v_isSharedCheck_6103_; 
v_a_6096_ = lean_ctor_get(v_x_6094_, 0);
v_isSharedCheck_6103_ = !lean_is_exclusive(v_x_6094_);
if (v_isSharedCheck_6103_ == 0)
{
v___x_6098_ = v_x_6094_;
v_isShared_6099_ = v_isSharedCheck_6103_;
goto v_resetjp_6097_;
}
else
{
lean_inc(v_a_6096_);
lean_dec(v_x_6094_);
v___x_6098_ = lean_box(0);
v_isShared_6099_ = v_isSharedCheck_6103_;
goto v_resetjp_6097_;
}
v_resetjp_6097_:
{
lean_object* v___x_6101_; 
if (v_isShared_6099_ == 0)
{
lean_ctor_set_tag(v___x_6098_, 1);
v___x_6101_ = v___x_6098_;
goto v_reusejp_6100_;
}
else
{
lean_object* v_reuseFailAlloc_6102_; 
v_reuseFailAlloc_6102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6102_, 0, v_a_6096_);
v___x_6101_ = v_reuseFailAlloc_6102_;
goto v_reusejp_6100_;
}
v_reusejp_6100_:
{
return v___x_6101_;
}
}
}
else
{
lean_object* v_a_6104_; lean_object* v___x_6106_; uint8_t v_isShared_6107_; uint8_t v_isSharedCheck_6111_; 
v_a_6104_ = lean_ctor_get(v_x_6094_, 0);
v_isSharedCheck_6111_ = !lean_is_exclusive(v_x_6094_);
if (v_isSharedCheck_6111_ == 0)
{
v___x_6106_ = v_x_6094_;
v_isShared_6107_ = v_isSharedCheck_6111_;
goto v_resetjp_6105_;
}
else
{
lean_inc(v_a_6104_);
lean_dec(v_x_6094_);
v___x_6106_ = lean_box(0);
v_isShared_6107_ = v_isSharedCheck_6111_;
goto v_resetjp_6105_;
}
v_resetjp_6105_:
{
lean_object* v___x_6109_; 
if (v_isShared_6107_ == 0)
{
lean_ctor_set_tag(v___x_6106_, 0);
v___x_6109_ = v___x_6106_;
goto v_reusejp_6108_;
}
else
{
lean_object* v_reuseFailAlloc_6110_; 
v_reuseFailAlloc_6110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6110_, 0, v_a_6104_);
v___x_6109_ = v_reuseFailAlloc_6110_;
goto v_reusejp_6108_;
}
v_reusejp_6108_:
{
return v___x_6109_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___redArg___boxed(lean_object* v_x_6112_, lean_object* v___y_6113_){
_start:
{
lean_object* v_res_6114_; 
v_res_6114_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___redArg(v_x_6112_);
return v_res_6114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__6(lean_object* v_opts_6115_, lean_object* v_opt_6116_){
_start:
{
lean_object* v_name_6117_; lean_object* v_defValue_6118_; lean_object* v_map_6119_; lean_object* v___x_6120_; 
v_name_6117_ = lean_ctor_get(v_opt_6116_, 0);
v_defValue_6118_ = lean_ctor_get(v_opt_6116_, 1);
v_map_6119_ = lean_ctor_get(v_opts_6115_, 0);
v___x_6120_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_6119_, v_name_6117_);
if (lean_obj_tag(v___x_6120_) == 0)
{
lean_inc(v_defValue_6118_);
return v_defValue_6118_;
}
else
{
lean_object* v_val_6121_; 
v_val_6121_ = lean_ctor_get(v___x_6120_, 0);
lean_inc(v_val_6121_);
lean_dec_ref_known(v___x_6120_, 1);
if (lean_obj_tag(v_val_6121_) == 3)
{
lean_object* v_v_6122_; 
v_v_6122_ = lean_ctor_get(v_val_6121_, 0);
lean_inc(v_v_6122_);
lean_dec_ref_known(v_val_6121_, 1);
return v_v_6122_;
}
else
{
lean_dec(v_val_6121_);
lean_inc(v_defValue_6118_);
return v_defValue_6118_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__6___boxed(lean_object* v_opts_6123_, lean_object* v_opt_6124_){
_start:
{
lean_object* v_res_6125_; 
v_res_6125_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__6(v_opts_6123_, v_opt_6124_);
lean_dec_ref(v_opt_6124_);
lean_dec_ref(v_opts_6123_);
return v_res_6125_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3_spec__4(size_t v_sz_6126_, size_t v_i_6127_, lean_object* v_bs_6128_){
_start:
{
uint8_t v___x_6129_; 
v___x_6129_ = lean_usize_dec_lt(v_i_6127_, v_sz_6126_);
if (v___x_6129_ == 0)
{
return v_bs_6128_;
}
else
{
lean_object* v_v_6130_; lean_object* v_msg_6131_; lean_object* v___x_6132_; lean_object* v_bs_x27_6133_; size_t v___x_6134_; size_t v___x_6135_; lean_object* v___x_6136_; 
v_v_6130_ = lean_array_uget_borrowed(v_bs_6128_, v_i_6127_);
v_msg_6131_ = lean_ctor_get(v_v_6130_, 1);
lean_inc_ref(v_msg_6131_);
v___x_6132_ = lean_unsigned_to_nat(0u);
v_bs_x27_6133_ = lean_array_uset(v_bs_6128_, v_i_6127_, v___x_6132_);
v___x_6134_ = ((size_t)1ULL);
v___x_6135_ = lean_usize_add(v_i_6127_, v___x_6134_);
v___x_6136_ = lean_array_uset(v_bs_x27_6133_, v_i_6127_, v_msg_6131_);
v_i_6127_ = v___x_6135_;
v_bs_6128_ = v___x_6136_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3_spec__4___boxed(lean_object* v_sz_6138_, lean_object* v_i_6139_, lean_object* v_bs_6140_){
_start:
{
size_t v_sz_boxed_6141_; size_t v_i_boxed_6142_; lean_object* v_res_6143_; 
v_sz_boxed_6141_ = lean_unbox_usize(v_sz_6138_);
lean_dec(v_sz_6138_);
v_i_boxed_6142_ = lean_unbox_usize(v_i_6139_);
lean_dec(v_i_6139_);
v_res_6143_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3_spec__4(v_sz_boxed_6141_, v_i_boxed_6142_, v_bs_6140_);
return v_res_6143_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___redArg(lean_object* v_oldTraces_6144_, lean_object* v_data_6145_, lean_object* v_ref_6146_, lean_object* v_msg_6147_, lean_object* v___y_6148_, lean_object* v___y_6149_, lean_object* v___y_6150_, lean_object* v___y_6151_){
_start:
{
lean_object* v_toCold_6153_; lean_object* v_currRecDepth_6154_; lean_object* v_ref_6155_; uint16_t v_optionFlags_6156_; uint8_t v_suppressElabErrors_6157_; uint8_t v_checkDeprecated_6158_; uint8_t v_isRecordingDeps_6159_; lean_object* v_ref_6160_; lean_object* v___x_6161_; lean_object* v___x_6162_; lean_object* v_traceState_6163_; lean_object* v_traces_6164_; lean_object* v___x_6165_; size_t v_sz_6166_; size_t v___x_6167_; lean_object* v___x_6168_; lean_object* v_msg_6169_; lean_object* v___x_6170_; lean_object* v_a_6171_; lean_object* v___x_6173_; uint8_t v_isShared_6174_; uint8_t v_isSharedCheck_6209_; 
v_toCold_6153_ = lean_ctor_get(v___y_6150_, 0);
v_currRecDepth_6154_ = lean_ctor_get(v___y_6150_, 1);
v_ref_6155_ = lean_ctor_get(v___y_6150_, 2);
v_optionFlags_6156_ = lean_ctor_get_uint16(v___y_6150_, sizeof(void*)*3);
v_suppressElabErrors_6157_ = lean_ctor_get_uint8(v___y_6150_, sizeof(void*)*3 + 2);
v_checkDeprecated_6158_ = lean_ctor_get_uint8(v___y_6150_, sizeof(void*)*3 + 3);
v_isRecordingDeps_6159_ = lean_ctor_get_uint8(v___y_6150_, sizeof(void*)*3 + 4);
v_ref_6160_ = l_Lean_replaceRef(v_ref_6146_, v_ref_6155_);
lean_inc(v_currRecDepth_6154_);
lean_inc_ref(v_toCold_6153_);
v___x_6161_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_6161_, 0, v_toCold_6153_);
lean_ctor_set(v___x_6161_, 1, v_currRecDepth_6154_);
lean_ctor_set(v___x_6161_, 2, v_ref_6160_);
lean_ctor_set_uint16(v___x_6161_, sizeof(void*)*3, v_optionFlags_6156_);
lean_ctor_set_uint8(v___x_6161_, sizeof(void*)*3 + 2, v_suppressElabErrors_6157_);
lean_ctor_set_uint8(v___x_6161_, sizeof(void*)*3 + 3, v_checkDeprecated_6158_);
lean_ctor_set_uint8(v___x_6161_, sizeof(void*)*3 + 4, v_isRecordingDeps_6159_);
v___x_6162_ = lean_st_ref_get(v___y_6151_);
v_traceState_6163_ = lean_ctor_get(v___x_6162_, 4);
lean_inc_ref(v_traceState_6163_);
lean_dec(v___x_6162_);
v_traces_6164_ = lean_ctor_get(v_traceState_6163_, 0);
lean_inc_ref(v_traces_6164_);
lean_dec_ref(v_traceState_6163_);
v___x_6165_ = l_Lean_PersistentArray_toArray___redArg(v_traces_6164_);
lean_dec_ref(v_traces_6164_);
v_sz_6166_ = lean_array_size(v___x_6165_);
v___x_6167_ = ((size_t)0ULL);
v___x_6168_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3_spec__4(v_sz_6166_, v___x_6167_, v___x_6165_);
v_msg_6169_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_6169_, 0, v_data_6145_);
lean_ctor_set(v_msg_6169_, 1, v_msg_6147_);
lean_ctor_set(v_msg_6169_, 2, v___x_6168_);
v___x_6170_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0_spec__0(v_msg_6169_, v___y_6148_, v___y_6149_, v___x_6161_, v___y_6151_);
lean_dec_ref_known(v___x_6161_, 3);
v_a_6171_ = lean_ctor_get(v___x_6170_, 0);
v_isSharedCheck_6209_ = !lean_is_exclusive(v___x_6170_);
if (v_isSharedCheck_6209_ == 0)
{
v___x_6173_ = v___x_6170_;
v_isShared_6174_ = v_isSharedCheck_6209_;
goto v_resetjp_6172_;
}
else
{
lean_inc(v_a_6171_);
lean_dec(v___x_6170_);
v___x_6173_ = lean_box(0);
v_isShared_6174_ = v_isSharedCheck_6209_;
goto v_resetjp_6172_;
}
v_resetjp_6172_:
{
lean_object* v___x_6175_; lean_object* v_traceState_6176_; lean_object* v_env_6177_; lean_object* v_nextMacroScope_6178_; lean_object* v_ngen_6179_; lean_object* v_auxDeclNGen_6180_; lean_object* v_cache_6181_; lean_object* v_recordedDeps_6182_; lean_object* v_messages_6183_; lean_object* v_infoState_6184_; lean_object* v_snapshotTasks_6185_; lean_object* v___x_6187_; uint8_t v_isShared_6188_; uint8_t v_isSharedCheck_6208_; 
v___x_6175_ = lean_st_ref_take(v___y_6151_);
v_traceState_6176_ = lean_ctor_get(v___x_6175_, 4);
v_env_6177_ = lean_ctor_get(v___x_6175_, 0);
v_nextMacroScope_6178_ = lean_ctor_get(v___x_6175_, 1);
v_ngen_6179_ = lean_ctor_get(v___x_6175_, 2);
v_auxDeclNGen_6180_ = lean_ctor_get(v___x_6175_, 3);
v_cache_6181_ = lean_ctor_get(v___x_6175_, 5);
v_recordedDeps_6182_ = lean_ctor_get(v___x_6175_, 6);
v_messages_6183_ = lean_ctor_get(v___x_6175_, 7);
v_infoState_6184_ = lean_ctor_get(v___x_6175_, 8);
v_snapshotTasks_6185_ = lean_ctor_get(v___x_6175_, 9);
v_isSharedCheck_6208_ = !lean_is_exclusive(v___x_6175_);
if (v_isSharedCheck_6208_ == 0)
{
v___x_6187_ = v___x_6175_;
v_isShared_6188_ = v_isSharedCheck_6208_;
goto v_resetjp_6186_;
}
else
{
lean_inc(v_snapshotTasks_6185_);
lean_inc(v_infoState_6184_);
lean_inc(v_messages_6183_);
lean_inc(v_recordedDeps_6182_);
lean_inc(v_cache_6181_);
lean_inc(v_traceState_6176_);
lean_inc(v_auxDeclNGen_6180_);
lean_inc(v_ngen_6179_);
lean_inc(v_nextMacroScope_6178_);
lean_inc(v_env_6177_);
lean_dec(v___x_6175_);
v___x_6187_ = lean_box(0);
v_isShared_6188_ = v_isSharedCheck_6208_;
goto v_resetjp_6186_;
}
v_resetjp_6186_:
{
uint64_t v_tid_6189_; lean_object* v___x_6191_; uint8_t v_isShared_6192_; uint8_t v_isSharedCheck_6206_; 
v_tid_6189_ = lean_ctor_get_uint64(v_traceState_6176_, sizeof(void*)*1);
v_isSharedCheck_6206_ = !lean_is_exclusive(v_traceState_6176_);
if (v_isSharedCheck_6206_ == 0)
{
lean_object* v_unused_6207_; 
v_unused_6207_ = lean_ctor_get(v_traceState_6176_, 0);
lean_dec(v_unused_6207_);
v___x_6191_ = v_traceState_6176_;
v_isShared_6192_ = v_isSharedCheck_6206_;
goto v_resetjp_6190_;
}
else
{
lean_dec(v_traceState_6176_);
v___x_6191_ = lean_box(0);
v_isShared_6192_ = v_isSharedCheck_6206_;
goto v_resetjp_6190_;
}
v_resetjp_6190_:
{
lean_object* v___x_6193_; lean_object* v___x_6194_; lean_object* v___x_6195_; lean_object* v___x_6197_; 
v___x_6193_ = lean_box(0);
v___x_6194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6194_, 0, v_ref_6146_);
lean_ctor_set(v___x_6194_, 1, v_a_6171_);
v___x_6195_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_6144_, v___x_6194_);
if (v_isShared_6192_ == 0)
{
lean_ctor_set(v___x_6191_, 0, v___x_6195_);
v___x_6197_ = v___x_6191_;
goto v_reusejp_6196_;
}
else
{
lean_object* v_reuseFailAlloc_6205_; 
v_reuseFailAlloc_6205_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_6205_, 0, v___x_6195_);
lean_ctor_set_uint64(v_reuseFailAlloc_6205_, sizeof(void*)*1, v_tid_6189_);
v___x_6197_ = v_reuseFailAlloc_6205_;
goto v_reusejp_6196_;
}
v_reusejp_6196_:
{
lean_object* v___x_6199_; 
if (v_isShared_6188_ == 0)
{
lean_ctor_set(v___x_6187_, 4, v___x_6197_);
v___x_6199_ = v___x_6187_;
goto v_reusejp_6198_;
}
else
{
lean_object* v_reuseFailAlloc_6204_; 
v_reuseFailAlloc_6204_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6204_, 0, v_env_6177_);
lean_ctor_set(v_reuseFailAlloc_6204_, 1, v_nextMacroScope_6178_);
lean_ctor_set(v_reuseFailAlloc_6204_, 2, v_ngen_6179_);
lean_ctor_set(v_reuseFailAlloc_6204_, 3, v_auxDeclNGen_6180_);
lean_ctor_set(v_reuseFailAlloc_6204_, 4, v___x_6197_);
lean_ctor_set(v_reuseFailAlloc_6204_, 5, v_cache_6181_);
lean_ctor_set(v_reuseFailAlloc_6204_, 6, v_recordedDeps_6182_);
lean_ctor_set(v_reuseFailAlloc_6204_, 7, v_messages_6183_);
lean_ctor_set(v_reuseFailAlloc_6204_, 8, v_infoState_6184_);
lean_ctor_set(v_reuseFailAlloc_6204_, 9, v_snapshotTasks_6185_);
v___x_6199_ = v_reuseFailAlloc_6204_;
goto v_reusejp_6198_;
}
v_reusejp_6198_:
{
lean_object* v___x_6200_; lean_object* v___x_6202_; 
v___x_6200_ = lean_st_ref_put(v___y_6151_, v___x_6199_);
if (v_isShared_6174_ == 0)
{
lean_ctor_set(v___x_6173_, 0, v___x_6193_);
v___x_6202_ = v___x_6173_;
goto v_reusejp_6201_;
}
else
{
lean_object* v_reuseFailAlloc_6203_; 
v_reuseFailAlloc_6203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6203_, 0, v___x_6193_);
v___x_6202_ = v_reuseFailAlloc_6203_;
goto v_reusejp_6201_;
}
v_reusejp_6201_:
{
return v___x_6202_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___redArg___boxed(lean_object* v_oldTraces_6210_, lean_object* v_data_6211_, lean_object* v_ref_6212_, lean_object* v_msg_6213_, lean_object* v___y_6214_, lean_object* v___y_6215_, lean_object* v___y_6216_, lean_object* v___y_6217_, lean_object* v___y_6218_){
_start:
{
lean_object* v_res_6219_; 
v_res_6219_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___redArg(v_oldTraces_6210_, v_data_6211_, v_ref_6212_, v_msg_6213_, v___y_6214_, v___y_6215_, v___y_6216_, v___y_6217_);
lean_dec(v___y_6217_);
lean_dec_ref(v___y_6216_);
lean_dec(v___y_6215_);
lean_dec_ref(v___y_6214_);
return v_res_6219_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__1(void){
_start:
{
lean_object* v___x_6221_; lean_object* v___x_6222_; 
v___x_6221_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__0));
v___x_6222_ = l_Lean_stringToMessageData(v___x_6221_);
return v___x_6222_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__2(void){
_start:
{
lean_object* v___x_6223_; double v___x_6224_; 
v___x_6223_ = lean_unsigned_to_nat(1000u);
v___x_6224_ = lean_float_of_nat(v___x_6223_);
return v___x_6224_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3(lean_object* v_cls_6225_, uint8_t v_collapsed_6226_, lean_object* v_tag_6227_, lean_object* v_opts_6228_, uint8_t v_clsEnabled_6229_, lean_object* v_oldTraces_6230_, lean_object* v_msg_6231_, lean_object* v_resStartStop_6232_, lean_object* v___y_6233_, lean_object* v___y_6234_, lean_object* v___y_6235_, lean_object* v___y_6236_, lean_object* v___y_6237_, lean_object* v___y_6238_, lean_object* v___y_6239_, lean_object* v___y_6240_, lean_object* v___y_6241_, lean_object* v___y_6242_, lean_object* v___y_6243_){
_start:
{
lean_object* v_fst_6245_; lean_object* v_snd_6246_; lean_object* v___y_6248_; lean_object* v___y_6249_; lean_object* v_data_6250_; lean_object* v_fst_6261_; lean_object* v_snd_6262_; lean_object* v___x_6263_; uint8_t v___x_6264_; lean_object* v___y_6266_; lean_object* v_a_6267_; uint8_t v___y_6282_; double v___y_6314_; 
v_fst_6245_ = lean_ctor_get(v_resStartStop_6232_, 0);
lean_inc(v_fst_6245_);
v_snd_6246_ = lean_ctor_get(v_resStartStop_6232_, 1);
lean_inc(v_snd_6246_);
lean_dec_ref(v_resStartStop_6232_);
v_fst_6261_ = lean_ctor_get(v_snd_6246_, 0);
lean_inc(v_fst_6261_);
v_snd_6262_ = lean_ctor_get(v_snd_6246_, 1);
lean_inc(v_snd_6262_);
lean_dec(v_snd_6246_);
v___x_6263_ = l_Lean_trace_profiler;
v___x_6264_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2(v_opts_6228_, v___x_6263_);
if (v___x_6264_ == 0)
{
v___y_6282_ = v___x_6264_;
goto v___jp_6281_;
}
else
{
lean_object* v___x_6319_; uint8_t v___x_6320_; 
v___x_6319_ = l_Lean_trace_profiler_useHeartbeats;
v___x_6320_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2(v_opts_6228_, v___x_6319_);
if (v___x_6320_ == 0)
{
lean_object* v___x_6321_; lean_object* v___x_6322_; double v___x_6323_; double v___x_6324_; double v___x_6325_; 
v___x_6321_ = l_Lean_trace_profiler_threshold;
v___x_6322_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__6(v_opts_6228_, v___x_6321_);
v___x_6323_ = lean_float_of_nat(v___x_6322_);
lean_dec(v___x_6322_);
v___x_6324_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__2, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__2_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__2);
v___x_6325_ = lean_float_div(v___x_6323_, v___x_6324_);
v___y_6314_ = v___x_6325_;
goto v___jp_6313_;
}
else
{
lean_object* v___x_6326_; lean_object* v___x_6327_; double v___x_6328_; 
v___x_6326_ = l_Lean_trace_profiler_threshold;
v___x_6327_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__6(v_opts_6228_, v___x_6326_);
v___x_6328_ = lean_float_of_nat(v___x_6327_);
lean_dec(v___x_6327_);
v___y_6314_ = v___x_6328_;
goto v___jp_6313_;
}
}
v___jp_6247_:
{
lean_object* v___x_6251_; 
lean_inc(v___y_6249_);
v___x_6251_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___redArg(v_oldTraces_6230_, v_data_6250_, v___y_6249_, v___y_6248_, v___y_6240_, v___y_6241_, v___y_6242_, v___y_6243_);
if (lean_obj_tag(v___x_6251_) == 0)
{
lean_object* v___x_6252_; 
lean_dec_ref_known(v___x_6251_, 1);
v___x_6252_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___redArg(v_fst_6245_);
return v___x_6252_;
}
else
{
lean_object* v_a_6253_; lean_object* v___x_6255_; uint8_t v_isShared_6256_; uint8_t v_isSharedCheck_6260_; 
lean_dec(v_fst_6245_);
v_a_6253_ = lean_ctor_get(v___x_6251_, 0);
v_isSharedCheck_6260_ = !lean_is_exclusive(v___x_6251_);
if (v_isSharedCheck_6260_ == 0)
{
v___x_6255_ = v___x_6251_;
v_isShared_6256_ = v_isSharedCheck_6260_;
goto v_resetjp_6254_;
}
else
{
lean_inc(v_a_6253_);
lean_dec(v___x_6251_);
v___x_6255_ = lean_box(0);
v_isShared_6256_ = v_isSharedCheck_6260_;
goto v_resetjp_6254_;
}
v_resetjp_6254_:
{
lean_object* v___x_6258_; 
if (v_isShared_6256_ == 0)
{
v___x_6258_ = v___x_6255_;
goto v_reusejp_6257_;
}
else
{
lean_object* v_reuseFailAlloc_6259_; 
v_reuseFailAlloc_6259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6259_, 0, v_a_6253_);
v___x_6258_ = v_reuseFailAlloc_6259_;
goto v_reusejp_6257_;
}
v_reusejp_6257_:
{
return v___x_6258_;
}
}
}
}
v___jp_6265_:
{
uint8_t v_result_6268_; lean_object* v___x_6269_; lean_object* v___x_6270_; double v___x_6271_; lean_object* v_data_6272_; 
v_result_6268_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__5(v_fst_6245_);
v___x_6269_ = lean_box(v_result_6268_);
v___x_6270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6270_, 0, v___x_6269_);
v___x_6271_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__0);
lean_inc_ref(v_tag_6227_);
lean_inc_ref(v___x_6270_);
lean_inc(v_cls_6225_);
v_data_6272_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_6272_, 0, v_cls_6225_);
lean_ctor_set(v_data_6272_, 1, v___x_6270_);
lean_ctor_set(v_data_6272_, 2, v_tag_6227_);
lean_ctor_set_float(v_data_6272_, sizeof(void*)*3, v___x_6271_);
lean_ctor_set_float(v_data_6272_, sizeof(void*)*3 + 8, v___x_6271_);
lean_ctor_set_uint8(v_data_6272_, sizeof(void*)*3 + 16, v_collapsed_6226_);
if (v___x_6264_ == 0)
{
lean_dec_ref_known(v___x_6270_, 1);
lean_dec(v_snd_6262_);
lean_dec(v_fst_6261_);
lean_dec_ref(v_tag_6227_);
lean_dec(v_cls_6225_);
v___y_6248_ = v_a_6267_;
v___y_6249_ = v___y_6266_;
v_data_6250_ = v_data_6272_;
goto v___jp_6247_;
}
else
{
lean_object* v_data_6273_; double v___x_6274_; double v___x_6275_; 
lean_dec_ref_known(v_data_6272_, 3);
v_data_6273_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_6273_, 0, v_cls_6225_);
lean_ctor_set(v_data_6273_, 1, v___x_6270_);
lean_ctor_set(v_data_6273_, 2, v_tag_6227_);
v___x_6274_ = lean_unbox_float(v_fst_6261_);
lean_dec(v_fst_6261_);
lean_ctor_set_float(v_data_6273_, sizeof(void*)*3, v___x_6274_);
v___x_6275_ = lean_unbox_float(v_snd_6262_);
lean_dec(v_snd_6262_);
lean_ctor_set_float(v_data_6273_, sizeof(void*)*3 + 8, v___x_6275_);
lean_ctor_set_uint8(v_data_6273_, sizeof(void*)*3 + 16, v_collapsed_6226_);
v___y_6248_ = v_a_6267_;
v___y_6249_ = v___y_6266_;
v_data_6250_ = v_data_6273_;
goto v___jp_6247_;
}
}
v___jp_6276_:
{
lean_object* v_ref_6277_; lean_object* v___x_6278_; 
v_ref_6277_ = lean_ctor_get(v___y_6242_, 2);
lean_inc(v___y_6243_);
lean_inc_ref(v___y_6242_);
lean_inc(v___y_6241_);
lean_inc_ref(v___y_6240_);
lean_inc(v___y_6239_);
lean_inc_ref(v___y_6238_);
lean_inc(v___y_6237_);
lean_inc_ref(v___y_6236_);
lean_inc(v___y_6235_);
lean_inc(v___y_6234_);
lean_inc_ref(v___y_6233_);
lean_inc(v_fst_6245_);
v___x_6278_ = lean_apply_13(v_msg_6231_, v_fst_6245_, v___y_6233_, v___y_6234_, v___y_6235_, v___y_6236_, v___y_6237_, v___y_6238_, v___y_6239_, v___y_6240_, v___y_6241_, v___y_6242_, v___y_6243_, lean_box(0));
if (lean_obj_tag(v___x_6278_) == 0)
{
lean_object* v_a_6279_; 
v_a_6279_ = lean_ctor_get(v___x_6278_, 0);
lean_inc(v_a_6279_);
lean_dec_ref_known(v___x_6278_, 1);
v___y_6266_ = v_ref_6277_;
v_a_6267_ = v_a_6279_;
goto v___jp_6265_;
}
else
{
lean_object* v___x_6280_; 
lean_dec_ref_known(v___x_6278_, 1);
v___x_6280_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___closed__1);
v___y_6266_ = v_ref_6277_;
v_a_6267_ = v___x_6280_;
goto v___jp_6265_;
}
}
v___jp_6281_:
{
if (v_clsEnabled_6229_ == 0)
{
if (v___y_6282_ == 0)
{
lean_object* v___x_6283_; lean_object* v_traceState_6284_; lean_object* v_env_6285_; lean_object* v_nextMacroScope_6286_; lean_object* v_ngen_6287_; lean_object* v_auxDeclNGen_6288_; lean_object* v_cache_6289_; lean_object* v_recordedDeps_6290_; lean_object* v_messages_6291_; lean_object* v_infoState_6292_; lean_object* v_snapshotTasks_6293_; lean_object* v___x_6295_; uint8_t v_isShared_6296_; uint8_t v_isSharedCheck_6312_; 
lean_dec(v_snd_6262_);
lean_dec(v_fst_6261_);
lean_dec_ref(v_msg_6231_);
lean_dec_ref(v_tag_6227_);
lean_dec(v_cls_6225_);
v___x_6283_ = lean_st_ref_take(v___y_6243_);
v_traceState_6284_ = lean_ctor_get(v___x_6283_, 4);
v_env_6285_ = lean_ctor_get(v___x_6283_, 0);
v_nextMacroScope_6286_ = lean_ctor_get(v___x_6283_, 1);
v_ngen_6287_ = lean_ctor_get(v___x_6283_, 2);
v_auxDeclNGen_6288_ = lean_ctor_get(v___x_6283_, 3);
v_cache_6289_ = lean_ctor_get(v___x_6283_, 5);
v_recordedDeps_6290_ = lean_ctor_get(v___x_6283_, 6);
v_messages_6291_ = lean_ctor_get(v___x_6283_, 7);
v_infoState_6292_ = lean_ctor_get(v___x_6283_, 8);
v_snapshotTasks_6293_ = lean_ctor_get(v___x_6283_, 9);
v_isSharedCheck_6312_ = !lean_is_exclusive(v___x_6283_);
if (v_isSharedCheck_6312_ == 0)
{
v___x_6295_ = v___x_6283_;
v_isShared_6296_ = v_isSharedCheck_6312_;
goto v_resetjp_6294_;
}
else
{
lean_inc(v_snapshotTasks_6293_);
lean_inc(v_infoState_6292_);
lean_inc(v_messages_6291_);
lean_inc(v_recordedDeps_6290_);
lean_inc(v_cache_6289_);
lean_inc(v_traceState_6284_);
lean_inc(v_auxDeclNGen_6288_);
lean_inc(v_ngen_6287_);
lean_inc(v_nextMacroScope_6286_);
lean_inc(v_env_6285_);
lean_dec(v___x_6283_);
v___x_6295_ = lean_box(0);
v_isShared_6296_ = v_isSharedCheck_6312_;
goto v_resetjp_6294_;
}
v_resetjp_6294_:
{
uint64_t v_tid_6297_; lean_object* v_traces_6298_; lean_object* v___x_6300_; uint8_t v_isShared_6301_; uint8_t v_isSharedCheck_6311_; 
v_tid_6297_ = lean_ctor_get_uint64(v_traceState_6284_, sizeof(void*)*1);
v_traces_6298_ = lean_ctor_get(v_traceState_6284_, 0);
v_isSharedCheck_6311_ = !lean_is_exclusive(v_traceState_6284_);
if (v_isSharedCheck_6311_ == 0)
{
v___x_6300_ = v_traceState_6284_;
v_isShared_6301_ = v_isSharedCheck_6311_;
goto v_resetjp_6299_;
}
else
{
lean_inc(v_traces_6298_);
lean_dec(v_traceState_6284_);
v___x_6300_ = lean_box(0);
v_isShared_6301_ = v_isSharedCheck_6311_;
goto v_resetjp_6299_;
}
v_resetjp_6299_:
{
lean_object* v___x_6302_; lean_object* v___x_6304_; 
v___x_6302_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_6230_, v_traces_6298_);
lean_dec_ref(v_traces_6298_);
if (v_isShared_6301_ == 0)
{
lean_ctor_set(v___x_6300_, 0, v___x_6302_);
v___x_6304_ = v___x_6300_;
goto v_reusejp_6303_;
}
else
{
lean_object* v_reuseFailAlloc_6310_; 
v_reuseFailAlloc_6310_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_6310_, 0, v___x_6302_);
lean_ctor_set_uint64(v_reuseFailAlloc_6310_, sizeof(void*)*1, v_tid_6297_);
v___x_6304_ = v_reuseFailAlloc_6310_;
goto v_reusejp_6303_;
}
v_reusejp_6303_:
{
lean_object* v___x_6306_; 
if (v_isShared_6296_ == 0)
{
lean_ctor_set(v___x_6295_, 4, v___x_6304_);
v___x_6306_ = v___x_6295_;
goto v_reusejp_6305_;
}
else
{
lean_object* v_reuseFailAlloc_6309_; 
v_reuseFailAlloc_6309_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6309_, 0, v_env_6285_);
lean_ctor_set(v_reuseFailAlloc_6309_, 1, v_nextMacroScope_6286_);
lean_ctor_set(v_reuseFailAlloc_6309_, 2, v_ngen_6287_);
lean_ctor_set(v_reuseFailAlloc_6309_, 3, v_auxDeclNGen_6288_);
lean_ctor_set(v_reuseFailAlloc_6309_, 4, v___x_6304_);
lean_ctor_set(v_reuseFailAlloc_6309_, 5, v_cache_6289_);
lean_ctor_set(v_reuseFailAlloc_6309_, 6, v_recordedDeps_6290_);
lean_ctor_set(v_reuseFailAlloc_6309_, 7, v_messages_6291_);
lean_ctor_set(v_reuseFailAlloc_6309_, 8, v_infoState_6292_);
lean_ctor_set(v_reuseFailAlloc_6309_, 9, v_snapshotTasks_6293_);
v___x_6306_ = v_reuseFailAlloc_6309_;
goto v_reusejp_6305_;
}
v_reusejp_6305_:
{
lean_object* v___x_6307_; lean_object* v___x_6308_; 
v___x_6307_ = lean_st_ref_put(v___y_6243_, v___x_6306_);
v___x_6308_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___redArg(v_fst_6245_);
return v___x_6308_;
}
}
}
}
}
else
{
goto v___jp_6276_;
}
}
else
{
goto v___jp_6276_;
}
}
v___jp_6313_:
{
double v___x_6315_; double v___x_6316_; double v___x_6317_; uint8_t v___x_6318_; 
v___x_6315_ = lean_unbox_float(v_snd_6262_);
v___x_6316_ = lean_unbox_float(v_fst_6261_);
v___x_6317_ = lean_float_sub(v___x_6315_, v___x_6316_);
v___x_6318_ = lean_float_decLt(v___y_6314_, v___x_6317_);
v___y_6282_ = v___x_6318_;
goto v___jp_6281_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3___boxed(lean_object** _args){
lean_object* v_cls_6329_ = _args[0];
lean_object* v_collapsed_6330_ = _args[1];
lean_object* v_tag_6331_ = _args[2];
lean_object* v_opts_6332_ = _args[3];
lean_object* v_clsEnabled_6333_ = _args[4];
lean_object* v_oldTraces_6334_ = _args[5];
lean_object* v_msg_6335_ = _args[6];
lean_object* v_resStartStop_6336_ = _args[7];
lean_object* v___y_6337_ = _args[8];
lean_object* v___y_6338_ = _args[9];
lean_object* v___y_6339_ = _args[10];
lean_object* v___y_6340_ = _args[11];
lean_object* v___y_6341_ = _args[12];
lean_object* v___y_6342_ = _args[13];
lean_object* v___y_6343_ = _args[14];
lean_object* v___y_6344_ = _args[15];
lean_object* v___y_6345_ = _args[16];
lean_object* v___y_6346_ = _args[17];
lean_object* v___y_6347_ = _args[18];
lean_object* v___y_6348_ = _args[19];
_start:
{
uint8_t v_collapsed_boxed_6349_; uint8_t v_clsEnabled_boxed_6350_; lean_object* v_res_6351_; 
v_collapsed_boxed_6349_ = lean_unbox(v_collapsed_6330_);
v_clsEnabled_boxed_6350_ = lean_unbox(v_clsEnabled_6333_);
v_res_6351_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3(v_cls_6329_, v_collapsed_boxed_6349_, v_tag_6331_, v_opts_6332_, v_clsEnabled_boxed_6350_, v_oldTraces_6334_, v_msg_6335_, v_resStartStop_6336_, v___y_6337_, v___y_6338_, v___y_6339_, v___y_6340_, v___y_6341_, v___y_6342_, v___y_6343_, v___y_6344_, v___y_6345_, v___y_6346_, v___y_6347_);
lean_dec(v___y_6347_);
lean_dec_ref(v___y_6346_);
lean_dec(v___y_6345_);
lean_dec_ref(v___y_6344_);
lean_dec(v___y_6343_);
lean_dec_ref(v___y_6342_);
lean_dec(v___y_6341_);
lean_dec_ref(v___y_6340_);
lean_dec(v___y_6339_);
lean_dec(v___y_6338_);
lean_dec_ref(v___y_6337_);
lean_dec_ref(v_opts_6332_);
return v_res_6351_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__2(void){
_start:
{
lean_object* v___x_6356_; lean_object* v___x_6357_; 
v___x_6356_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__1));
v___x_6357_ = l_Lean_stringToMessageData(v___x_6356_);
return v___x_6357_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg(lean_object* v_as_x27_6358_, lean_object* v_b_6359_, lean_object* v___y_6360_, lean_object* v___y_6361_, lean_object* v___y_6362_, lean_object* v___y_6363_, lean_object* v___y_6364_, lean_object* v___y_6365_, lean_object* v___y_6366_, lean_object* v___y_6367_, lean_object* v___y_6368_, lean_object* v___y_6369_, lean_object* v___y_6370_){
_start:
{
if (lean_obj_tag(v_as_x27_6358_) == 0)
{
lean_object* v___x_6372_; 
v___x_6372_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6372_, 0, v_b_6359_);
return v___x_6372_;
}
else
{
lean_object* v_head_6373_; lean_object* v_toCold_6374_; lean_object* v_options_6375_; lean_object* v_tail_6376_; lean_object* v_name_6377_; lean_object* v_run_x27_6378_; lean_object* v_inheritedTraceOptions_6379_; uint8_t v_hasTrace_6380_; lean_object* v___x_6381_; uint8_t v___y_6383_; lean_object* v___x_6388_; lean_object* v___y_6390_; 
lean_dec_ref(v_b_6359_);
v_head_6373_ = lean_ctor_get(v_as_x27_6358_, 0);
v_toCold_6374_ = lean_ctor_get(v___y_6369_, 0);
v_options_6375_ = lean_ctor_get(v_toCold_6374_, 2);
v_tail_6376_ = lean_ctor_get(v_as_x27_6358_, 1);
v_name_6377_ = lean_ctor_get(v_head_6373_, 0);
v_run_x27_6378_ = lean_ctor_get(v_head_6373_, 1);
v_inheritedTraceOptions_6379_ = lean_ctor_get(v_toCold_6374_, 11);
v_hasTrace_6380_ = lean_ctor_get_uint8(v_options_6375_, sizeof(void*)*1);
v___x_6381_ = lean_box(0);
v___x_6388_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__0));
if (v_hasTrace_6380_ == 0)
{
lean_object* v___x_6418_; 
lean_inc_ref(v_run_x27_6378_);
lean_inc(v___y_6370_);
lean_inc_ref(v___y_6369_);
lean_inc(v___y_6368_);
lean_inc_ref(v___y_6367_);
lean_inc(v___y_6366_);
lean_inc_ref(v___y_6365_);
lean_inc(v___y_6364_);
lean_inc_ref(v___y_6363_);
lean_inc(v___y_6362_);
lean_inc(v___y_6361_);
lean_inc_ref(v___y_6360_);
v___x_6418_ = lean_apply_12(v_run_x27_6378_, v___y_6360_, v___y_6361_, v___y_6362_, v___y_6363_, v___y_6364_, v___y_6365_, v___y_6366_, v___y_6367_, v___y_6368_, v___y_6369_, v___y_6370_, lean_box(0));
v___y_6390_ = v___x_6418_;
goto v___jp_6389_;
}
else
{
lean_object* v___f_6419_; lean_object* v___x_6420_; lean_object* v___x_6421_; lean_object* v___x_6422_; uint8_t v___x_6423_; lean_object* v___y_6425_; lean_object* v___y_6426_; lean_object* v_a_6427_; lean_object* v___y_6440_; lean_object* v___y_6441_; lean_object* v_a_6442_; 
lean_inc(v_name_6377_);
v___f_6419_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___lam__0___boxed), 14, 1);
lean_closure_set(v___f_6419_, 0, v_name_6377_);
v___x_6420_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_6421_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_mapSimpHyps_go_spec__0___redArg___closed__1));
v___x_6422_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_6423_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6379_, v_options_6375_, v___x_6422_);
if (v___x_6423_ == 0)
{
lean_object* v___x_6492_; uint8_t v___x_6493_; 
v___x_6492_ = l_Lean_trace_profiler;
v___x_6493_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2(v_options_6375_, v___x_6492_);
if (v___x_6493_ == 0)
{
lean_object* v___x_6494_; 
lean_dec_ref(v___f_6419_);
lean_inc_ref(v_run_x27_6378_);
lean_inc(v___y_6370_);
lean_inc_ref(v___y_6369_);
lean_inc(v___y_6368_);
lean_inc_ref(v___y_6367_);
lean_inc(v___y_6366_);
lean_inc_ref(v___y_6365_);
lean_inc(v___y_6364_);
lean_inc_ref(v___y_6363_);
lean_inc(v___y_6362_);
lean_inc(v___y_6361_);
lean_inc_ref(v___y_6360_);
v___x_6494_ = lean_apply_12(v_run_x27_6378_, v___y_6360_, v___y_6361_, v___y_6362_, v___y_6363_, v___y_6364_, v___y_6365_, v___y_6366_, v___y_6367_, v___y_6368_, v___y_6369_, v___y_6370_, lean_box(0));
v___y_6390_ = v___x_6494_;
goto v___jp_6389_;
}
else
{
goto v___jp_6451_;
}
}
else
{
goto v___jp_6451_;
}
v___jp_6424_:
{
lean_object* v___x_6428_; double v___x_6429_; double v___x_6430_; double v___x_6431_; double v___x_6432_; double v___x_6433_; lean_object* v___x_6434_; lean_object* v___x_6435_; lean_object* v___x_6436_; lean_object* v___x_6437_; lean_object* v___x_6438_; 
v___x_6428_ = lean_io_mono_nanos_now();
v___x_6429_ = lean_float_of_nat(v___y_6426_);
lean_dec(v___y_6426_);
v___x_6430_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__13, &l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__13_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_run___closed__13);
v___x_6431_ = lean_float_div(v___x_6429_, v___x_6430_);
v___x_6432_ = lean_float_of_nat(v___x_6428_);
lean_dec(v___x_6428_);
v___x_6433_ = lean_float_div(v___x_6432_, v___x_6430_);
v___x_6434_ = lean_box_float(v___x_6431_);
v___x_6435_ = lean_box_float(v___x_6433_);
v___x_6436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6436_, 0, v___x_6434_);
lean_ctor_set(v___x_6436_, 1, v___x_6435_);
v___x_6437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6437_, 0, v_a_6427_);
lean_ctor_set(v___x_6437_, 1, v___x_6436_);
v___x_6438_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3(v___x_6420_, v_hasTrace_6380_, v___x_6421_, v_options_6375_, v___x_6423_, v___y_6425_, v___f_6419_, v___x_6437_, v___y_6360_, v___y_6361_, v___y_6362_, v___y_6363_, v___y_6364_, v___y_6365_, v___y_6366_, v___y_6367_, v___y_6368_, v___y_6369_, v___y_6370_);
v___y_6390_ = v___x_6438_;
goto v___jp_6389_;
}
v___jp_6439_:
{
lean_object* v___x_6443_; double v___x_6444_; double v___x_6445_; lean_object* v___x_6446_; lean_object* v___x_6447_; lean_object* v___x_6448_; lean_object* v___x_6449_; lean_object* v___x_6450_; 
v___x_6443_ = lean_io_get_num_heartbeats();
v___x_6444_ = lean_float_of_nat(v___y_6440_);
lean_dec(v___y_6440_);
v___x_6445_ = lean_float_of_nat(v___x_6443_);
lean_dec(v___x_6443_);
v___x_6446_ = lean_box_float(v___x_6444_);
v___x_6447_ = lean_box_float(v___x_6445_);
v___x_6448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6448_, 0, v___x_6446_);
lean_ctor_set(v___x_6448_, 1, v___x_6447_);
v___x_6449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6449_, 0, v_a_6442_);
lean_ctor_set(v___x_6449_, 1, v___x_6448_);
v___x_6450_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3(v___x_6420_, v_hasTrace_6380_, v___x_6421_, v_options_6375_, v___x_6423_, v___y_6441_, v___f_6419_, v___x_6449_, v___y_6360_, v___y_6361_, v___y_6362_, v___y_6363_, v___y_6364_, v___y_6365_, v___y_6366_, v___y_6367_, v___y_6368_, v___y_6369_, v___y_6370_);
v___y_6390_ = v___x_6450_;
goto v___jp_6389_;
}
v___jp_6451_:
{
lean_object* v___x_6452_; lean_object* v_a_6453_; lean_object* v___x_6454_; uint8_t v___x_6455_; 
v___x_6452_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__1___redArg(v___y_6370_);
v_a_6453_ = lean_ctor_get(v___x_6452_, 0);
lean_inc(v_a_6453_);
lean_dec_ref(v___x_6452_);
v___x_6454_ = l_Lean_trace_profiler_useHeartbeats;
v___x_6455_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__2(v_options_6375_, v___x_6454_);
if (v___x_6455_ == 0)
{
lean_object* v___x_6456_; lean_object* v___x_6457_; 
v___x_6456_ = lean_io_mono_nanos_now();
lean_inc_ref(v_run_x27_6378_);
lean_inc(v___y_6370_);
lean_inc_ref(v___y_6369_);
lean_inc(v___y_6368_);
lean_inc_ref(v___y_6367_);
lean_inc(v___y_6366_);
lean_inc_ref(v___y_6365_);
lean_inc(v___y_6364_);
lean_inc_ref(v___y_6363_);
lean_inc(v___y_6362_);
lean_inc(v___y_6361_);
lean_inc_ref(v___y_6360_);
v___x_6457_ = lean_apply_12(v_run_x27_6378_, v___y_6360_, v___y_6361_, v___y_6362_, v___y_6363_, v___y_6364_, v___y_6365_, v___y_6366_, v___y_6367_, v___y_6368_, v___y_6369_, v___y_6370_, lean_box(0));
if (lean_obj_tag(v___x_6457_) == 0)
{
lean_object* v_a_6458_; lean_object* v___x_6460_; uint8_t v_isShared_6461_; uint8_t v_isSharedCheck_6465_; 
v_a_6458_ = lean_ctor_get(v___x_6457_, 0);
v_isSharedCheck_6465_ = !lean_is_exclusive(v___x_6457_);
if (v_isSharedCheck_6465_ == 0)
{
v___x_6460_ = v___x_6457_;
v_isShared_6461_ = v_isSharedCheck_6465_;
goto v_resetjp_6459_;
}
else
{
lean_inc(v_a_6458_);
lean_dec(v___x_6457_);
v___x_6460_ = lean_box(0);
v_isShared_6461_ = v_isSharedCheck_6465_;
goto v_resetjp_6459_;
}
v_resetjp_6459_:
{
lean_object* v___x_6463_; 
if (v_isShared_6461_ == 0)
{
lean_ctor_set_tag(v___x_6460_, 1);
v___x_6463_ = v___x_6460_;
goto v_reusejp_6462_;
}
else
{
lean_object* v_reuseFailAlloc_6464_; 
v_reuseFailAlloc_6464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6464_, 0, v_a_6458_);
v___x_6463_ = v_reuseFailAlloc_6464_;
goto v_reusejp_6462_;
}
v_reusejp_6462_:
{
v___y_6425_ = v_a_6453_;
v___y_6426_ = v___x_6456_;
v_a_6427_ = v___x_6463_;
goto v___jp_6424_;
}
}
}
else
{
lean_object* v_a_6466_; lean_object* v___x_6468_; uint8_t v_isShared_6469_; uint8_t v_isSharedCheck_6473_; 
v_a_6466_ = lean_ctor_get(v___x_6457_, 0);
v_isSharedCheck_6473_ = !lean_is_exclusive(v___x_6457_);
if (v_isSharedCheck_6473_ == 0)
{
v___x_6468_ = v___x_6457_;
v_isShared_6469_ = v_isSharedCheck_6473_;
goto v_resetjp_6467_;
}
else
{
lean_inc(v_a_6466_);
lean_dec(v___x_6457_);
v___x_6468_ = lean_box(0);
v_isShared_6469_ = v_isSharedCheck_6473_;
goto v_resetjp_6467_;
}
v_resetjp_6467_:
{
lean_object* v___x_6471_; 
if (v_isShared_6469_ == 0)
{
lean_ctor_set_tag(v___x_6468_, 0);
v___x_6471_ = v___x_6468_;
goto v_reusejp_6470_;
}
else
{
lean_object* v_reuseFailAlloc_6472_; 
v_reuseFailAlloc_6472_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6472_, 0, v_a_6466_);
v___x_6471_ = v_reuseFailAlloc_6472_;
goto v_reusejp_6470_;
}
v_reusejp_6470_:
{
v___y_6425_ = v_a_6453_;
v___y_6426_ = v___x_6456_;
v_a_6427_ = v___x_6471_;
goto v___jp_6424_;
}
}
}
}
else
{
lean_object* v___x_6474_; lean_object* v___x_6475_; 
v___x_6474_ = lean_io_get_num_heartbeats();
lean_inc_ref(v_run_x27_6378_);
lean_inc(v___y_6370_);
lean_inc_ref(v___y_6369_);
lean_inc(v___y_6368_);
lean_inc_ref(v___y_6367_);
lean_inc(v___y_6366_);
lean_inc_ref(v___y_6365_);
lean_inc(v___y_6364_);
lean_inc_ref(v___y_6363_);
lean_inc(v___y_6362_);
lean_inc(v___y_6361_);
lean_inc_ref(v___y_6360_);
v___x_6475_ = lean_apply_12(v_run_x27_6378_, v___y_6360_, v___y_6361_, v___y_6362_, v___y_6363_, v___y_6364_, v___y_6365_, v___y_6366_, v___y_6367_, v___y_6368_, v___y_6369_, v___y_6370_, lean_box(0));
if (lean_obj_tag(v___x_6475_) == 0)
{
lean_object* v_a_6476_; lean_object* v___x_6478_; uint8_t v_isShared_6479_; uint8_t v_isSharedCheck_6483_; 
v_a_6476_ = lean_ctor_get(v___x_6475_, 0);
v_isSharedCheck_6483_ = !lean_is_exclusive(v___x_6475_);
if (v_isSharedCheck_6483_ == 0)
{
v___x_6478_ = v___x_6475_;
v_isShared_6479_ = v_isSharedCheck_6483_;
goto v_resetjp_6477_;
}
else
{
lean_inc(v_a_6476_);
lean_dec(v___x_6475_);
v___x_6478_ = lean_box(0);
v_isShared_6479_ = v_isSharedCheck_6483_;
goto v_resetjp_6477_;
}
v_resetjp_6477_:
{
lean_object* v___x_6481_; 
if (v_isShared_6479_ == 0)
{
lean_ctor_set_tag(v___x_6478_, 1);
v___x_6481_ = v___x_6478_;
goto v_reusejp_6480_;
}
else
{
lean_object* v_reuseFailAlloc_6482_; 
v_reuseFailAlloc_6482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6482_, 0, v_a_6476_);
v___x_6481_ = v_reuseFailAlloc_6482_;
goto v_reusejp_6480_;
}
v_reusejp_6480_:
{
v___y_6440_ = v___x_6474_;
v___y_6441_ = v_a_6453_;
v_a_6442_ = v___x_6481_;
goto v___jp_6439_;
}
}
}
else
{
lean_object* v_a_6484_; lean_object* v___x_6486_; uint8_t v_isShared_6487_; uint8_t v_isSharedCheck_6491_; 
v_a_6484_ = lean_ctor_get(v___x_6475_, 0);
v_isSharedCheck_6491_ = !lean_is_exclusive(v___x_6475_);
if (v_isSharedCheck_6491_ == 0)
{
v___x_6486_ = v___x_6475_;
v_isShared_6487_ = v_isSharedCheck_6491_;
goto v_resetjp_6485_;
}
else
{
lean_inc(v_a_6484_);
lean_dec(v___x_6475_);
v___x_6486_ = lean_box(0);
v_isShared_6487_ = v_isSharedCheck_6491_;
goto v_resetjp_6485_;
}
v_resetjp_6485_:
{
lean_object* v___x_6489_; 
if (v_isShared_6487_ == 0)
{
lean_ctor_set_tag(v___x_6486_, 0);
v___x_6489_ = v___x_6486_;
goto v_reusejp_6488_;
}
else
{
lean_object* v_reuseFailAlloc_6490_; 
v_reuseFailAlloc_6490_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6490_, 0, v_a_6484_);
v___x_6489_ = v_reuseFailAlloc_6490_;
goto v_reusejp_6488_;
}
v_reusejp_6488_:
{
v___y_6440_ = v___x_6474_;
v___y_6441_ = v_a_6453_;
v_a_6442_ = v___x_6489_;
goto v___jp_6439_;
}
}
}
}
}
}
v___jp_6382_:
{
lean_object* v___x_6384_; lean_object* v___x_6385_; lean_object* v___x_6386_; lean_object* v___x_6387_; 
v___x_6384_ = lean_box(v___y_6383_);
v___x_6385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6385_, 0, v___x_6384_);
v___x_6386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6386_, 0, v___x_6385_);
lean_ctor_set(v___x_6386_, 1, v___x_6381_);
v___x_6387_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6387_, 0, v___x_6386_);
return v___x_6387_;
}
v___jp_6389_:
{
if (lean_obj_tag(v___y_6390_) == 0)
{
lean_object* v_a_6391_; uint8_t v___x_6392_; 
v_a_6391_ = lean_ctor_get(v___y_6390_, 0);
lean_inc(v_a_6391_);
lean_dec_ref_known(v___y_6390_, 1);
v___x_6392_ = lean_unbox(v_a_6391_);
if (v___x_6392_ == 0)
{
lean_dec(v_a_6391_);
v_as_x27_6358_ = v_tail_6376_;
v_b_6359_ = v___x_6388_;
goto _start;
}
else
{
if (v_hasTrace_6380_ == 0)
{
uint8_t v___x_6394_; 
v___x_6394_ = lean_unbox(v_a_6391_);
lean_dec(v_a_6391_);
v___y_6383_ = v___x_6394_;
goto v___jp_6382_;
}
else
{
lean_object* v___x_6395_; lean_object* v___x_6396_; uint8_t v___x_6397_; 
v___x_6395_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_6396_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_6397_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6379_, v_options_6375_, v___x_6396_);
if (v___x_6397_ == 0)
{
uint8_t v___x_6398_; 
v___x_6398_ = lean_unbox(v_a_6391_);
lean_dec(v_a_6391_);
v___y_6383_ = v___x_6398_;
goto v___jp_6382_;
}
else
{
lean_object* v___x_6399_; lean_object* v___x_6400_; 
v___x_6399_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__2, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__2);
v___x_6400_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg(v___x_6395_, v___x_6399_, v___y_6367_, v___y_6368_, v___y_6369_, v___y_6370_);
if (lean_obj_tag(v___x_6400_) == 0)
{
uint8_t v___x_6401_; 
lean_dec_ref_known(v___x_6400_, 1);
v___x_6401_ = lean_unbox(v_a_6391_);
lean_dec(v_a_6391_);
v___y_6383_ = v___x_6401_;
goto v___jp_6382_;
}
else
{
lean_object* v_a_6402_; lean_object* v___x_6404_; uint8_t v_isShared_6405_; uint8_t v_isSharedCheck_6409_; 
lean_dec(v_a_6391_);
v_a_6402_ = lean_ctor_get(v___x_6400_, 0);
v_isSharedCheck_6409_ = !lean_is_exclusive(v___x_6400_);
if (v_isSharedCheck_6409_ == 0)
{
v___x_6404_ = v___x_6400_;
v_isShared_6405_ = v_isSharedCheck_6409_;
goto v_resetjp_6403_;
}
else
{
lean_inc(v_a_6402_);
lean_dec(v___x_6400_);
v___x_6404_ = lean_box(0);
v_isShared_6405_ = v_isSharedCheck_6409_;
goto v_resetjp_6403_;
}
v_resetjp_6403_:
{
lean_object* v___x_6407_; 
if (v_isShared_6405_ == 0)
{
v___x_6407_ = v___x_6404_;
goto v_reusejp_6406_;
}
else
{
lean_object* v_reuseFailAlloc_6408_; 
v_reuseFailAlloc_6408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6408_, 0, v_a_6402_);
v___x_6407_ = v_reuseFailAlloc_6408_;
goto v_reusejp_6406_;
}
v_reusejp_6406_:
{
return v___x_6407_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_6410_; lean_object* v___x_6412_; uint8_t v_isShared_6413_; uint8_t v_isSharedCheck_6417_; 
v_a_6410_ = lean_ctor_get(v___y_6390_, 0);
v_isSharedCheck_6417_ = !lean_is_exclusive(v___y_6390_);
if (v_isSharedCheck_6417_ == 0)
{
v___x_6412_ = v___y_6390_;
v_isShared_6413_ = v_isSharedCheck_6417_;
goto v_resetjp_6411_;
}
else
{
lean_inc(v_a_6410_);
lean_dec(v___y_6390_);
v___x_6412_ = lean_box(0);
v_isShared_6413_ = v_isSharedCheck_6417_;
goto v_resetjp_6411_;
}
v_resetjp_6411_:
{
lean_object* v___x_6415_; 
if (v_isShared_6413_ == 0)
{
v___x_6415_ = v___x_6412_;
goto v_reusejp_6414_;
}
else
{
lean_object* v_reuseFailAlloc_6416_; 
v_reuseFailAlloc_6416_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6416_, 0, v_a_6410_);
v___x_6415_ = v_reuseFailAlloc_6416_;
goto v_reusejp_6414_;
}
v_reusejp_6414_:
{
return v___x_6415_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___boxed(lean_object* v_as_x27_6495_, lean_object* v_b_6496_, lean_object* v___y_6497_, lean_object* v___y_6498_, lean_object* v___y_6499_, lean_object* v___y_6500_, lean_object* v___y_6501_, lean_object* v___y_6502_, lean_object* v___y_6503_, lean_object* v___y_6504_, lean_object* v___y_6505_, lean_object* v___y_6506_, lean_object* v___y_6507_, lean_object* v___y_6508_){
_start:
{
lean_object* v_res_6509_; 
v_res_6509_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg(v_as_x27_6495_, v_b_6496_, v___y_6497_, v___y_6498_, v___y_6499_, v___y_6500_, v___y_6501_, v___y_6502_, v___y_6503_, v___y_6504_, v___y_6505_, v___y_6506_, v___y_6507_);
lean_dec(v___y_6507_);
lean_dec_ref(v___y_6506_);
lean_dec(v___y_6505_);
lean_dec_ref(v___y_6504_);
lean_dec(v___y_6503_);
lean_dec_ref(v___y_6502_);
lean_dec(v___y_6501_);
lean_dec_ref(v___y_6500_);
lean_dec(v___y_6499_);
lean_dec(v___y_6498_);
lean_dec_ref(v___y_6497_);
lean_dec(v_as_x27_6495_);
return v_res_6509_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__2(void){
_start:
{
lean_object* v___x_6512_; lean_object* v___x_6513_; 
v___x_6512_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__1));
v___x_6513_ = l_Lean_stringToMessageData(v___x_6512_);
return v___x_6513_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__4(void){
_start:
{
lean_object* v___x_6515_; lean_object* v___x_6516_; 
v___x_6515_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__3));
v___x_6516_ = l_Lean_stringToMessageData(v___x_6515_);
return v___x_6516_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go(lean_object* v_passes_6517_, lean_object* v_a_6518_, lean_object* v_a_6519_, lean_object* v_a_6520_, lean_object* v_a_6521_, lean_object* v_a_6522_, lean_object* v_a_6523_, lean_object* v_a_6524_, lean_object* v_a_6525_, lean_object* v_a_6526_, lean_object* v_a_6527_, lean_object* v_a_6528_){
_start:
{
lean_object* v___x_6530_; lean_object* v___x_6531_; 
v___x_6530_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__0));
v___x_6531_ = l_Lean_Core_checkSystem(v___x_6530_, v_a_6527_, v_a_6528_);
if (lean_obj_tag(v___x_6531_) == 0)
{
lean_object* v___x_6532_; lean_object* v_caches_6533_; lean_object* v_typeAnalysis_6534_; lean_object* v_target_6535_; lean_object* v_hypotheses_6536_; lean_object* v_eprBvProblem_6537_; lean_object* v___x_6539_; uint8_t v_isShared_6540_; uint8_t v_isSharedCheck_6622_; 
lean_dec_ref_known(v___x_6531_, 1);
v___x_6532_ = lean_st_ref_take(v_a_6519_);
v_caches_6533_ = lean_ctor_get(v___x_6532_, 0);
v_typeAnalysis_6534_ = lean_ctor_get(v___x_6532_, 1);
v_target_6535_ = lean_ctor_get(v___x_6532_, 2);
v_hypotheses_6536_ = lean_ctor_get(v___x_6532_, 3);
v_eprBvProblem_6537_ = lean_ctor_get(v___x_6532_, 4);
v_isSharedCheck_6622_ = !lean_is_exclusive(v___x_6532_);
if (v_isSharedCheck_6622_ == 0)
{
v___x_6539_ = v___x_6532_;
v_isShared_6540_ = v_isSharedCheck_6622_;
goto v_resetjp_6538_;
}
else
{
lean_inc(v_eprBvProblem_6537_);
lean_inc(v_hypotheses_6536_);
lean_inc(v_target_6535_);
lean_inc(v_typeAnalysis_6534_);
lean_inc(v_caches_6533_);
lean_dec(v___x_6532_);
v___x_6539_ = lean_box(0);
v_isShared_6540_ = v_isSharedCheck_6622_;
goto v_resetjp_6538_;
}
v_resetjp_6538_:
{
uint8_t v___x_6541_; lean_object* v___x_6543_; 
v___x_6541_ = 0;
if (v_isShared_6540_ == 0)
{
v___x_6543_ = v___x_6539_;
goto v_reusejp_6542_;
}
else
{
lean_object* v_reuseFailAlloc_6621_; 
v_reuseFailAlloc_6621_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_6621_, 0, v_caches_6533_);
lean_ctor_set(v_reuseFailAlloc_6621_, 1, v_typeAnalysis_6534_);
lean_ctor_set(v_reuseFailAlloc_6621_, 2, v_target_6535_);
lean_ctor_set(v_reuseFailAlloc_6621_, 3, v_hypotheses_6536_);
lean_ctor_set(v_reuseFailAlloc_6621_, 4, v_eprBvProblem_6537_);
v___x_6543_ = v_reuseFailAlloc_6621_;
goto v_reusejp_6542_;
}
v_reusejp_6542_:
{
lean_object* v___x_6544_; lean_object* v___x_6545_; lean_object* v___x_6546_; 
lean_ctor_set_uint8(v___x_6543_, sizeof(void*)*5, v___x_6541_);
v___x_6544_ = lean_st_ref_put(v_a_6519_, v___x_6543_);
v___x_6545_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg___closed__0));
v___x_6546_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg(v_passes_6517_, v___x_6545_, v_a_6518_, v_a_6519_, v_a_6520_, v_a_6521_, v_a_6522_, v_a_6523_, v_a_6524_, v_a_6525_, v_a_6526_, v_a_6527_, v_a_6528_);
if (lean_obj_tag(v___x_6546_) == 0)
{
lean_object* v_a_6547_; lean_object* v___x_6549_; uint8_t v_isShared_6550_; uint8_t v_isSharedCheck_6612_; 
v_a_6547_ = lean_ctor_get(v___x_6546_, 0);
v_isSharedCheck_6612_ = !lean_is_exclusive(v___x_6546_);
if (v_isSharedCheck_6612_ == 0)
{
v___x_6549_ = v___x_6546_;
v_isShared_6550_ = v_isSharedCheck_6612_;
goto v_resetjp_6548_;
}
else
{
lean_inc(v_a_6547_);
lean_dec(v___x_6546_);
v___x_6549_ = lean_box(0);
v_isShared_6550_ = v_isSharedCheck_6612_;
goto v_resetjp_6548_;
}
v_resetjp_6548_:
{
lean_object* v_fst_6551_; 
v_fst_6551_ = lean_ctor_get(v_a_6547_, 0);
lean_inc(v_fst_6551_);
lean_dec(v_a_6547_);
if (lean_obj_tag(v_fst_6551_) == 0)
{
lean_object* v___x_6552_; uint8_t v_didChange_6553_; 
v___x_6552_ = lean_st_ref_get(v_a_6519_);
v_didChange_6553_ = lean_ctor_get_uint8(v___x_6552_, sizeof(void*)*5);
lean_dec(v___x_6552_);
if (v_didChange_6553_ == 0)
{
lean_object* v_toCold_6554_; lean_object* v_options_6555_; uint8_t v_hasTrace_6556_; 
v_toCold_6554_ = lean_ctor_get(v_a_6527_, 0);
v_options_6555_ = lean_ctor_get(v_toCold_6554_, 2);
v_hasTrace_6556_ = lean_ctor_get_uint8(v_options_6555_, sizeof(void*)*1);
if (v_hasTrace_6556_ == 0)
{
lean_object* v___x_6557_; lean_object* v___x_6559_; 
v___x_6557_ = lean_box(v_didChange_6553_);
if (v_isShared_6550_ == 0)
{
lean_ctor_set(v___x_6549_, 0, v___x_6557_);
v___x_6559_ = v___x_6549_;
goto v_reusejp_6558_;
}
else
{
lean_object* v_reuseFailAlloc_6560_; 
v_reuseFailAlloc_6560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6560_, 0, v___x_6557_);
v___x_6559_ = v_reuseFailAlloc_6560_;
goto v_reusejp_6558_;
}
v_reusejp_6558_:
{
return v___x_6559_;
}
}
else
{
lean_object* v_inheritedTraceOptions_6561_; lean_object* v___x_6562_; lean_object* v___x_6563_; uint8_t v___x_6564_; 
v_inheritedTraceOptions_6561_ = lean_ctor_get(v_toCold_6554_, 11);
v___x_6562_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_6563_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_6564_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6561_, v_options_6555_, v___x_6563_);
if (v___x_6564_ == 0)
{
lean_object* v___x_6565_; lean_object* v___x_6567_; 
v___x_6565_ = lean_box(v_didChange_6553_);
if (v_isShared_6550_ == 0)
{
lean_ctor_set(v___x_6549_, 0, v___x_6565_);
v___x_6567_ = v___x_6549_;
goto v_reusejp_6566_;
}
else
{
lean_object* v_reuseFailAlloc_6568_; 
v_reuseFailAlloc_6568_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6568_, 0, v___x_6565_);
v___x_6567_ = v_reuseFailAlloc_6568_;
goto v_reusejp_6566_;
}
v_reusejp_6566_:
{
return v___x_6567_;
}
}
else
{
lean_object* v___x_6569_; lean_object* v___x_6570_; 
lean_del_object(v___x_6549_);
v___x_6569_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__2);
v___x_6570_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg(v___x_6562_, v___x_6569_, v_a_6525_, v_a_6526_, v_a_6527_, v_a_6528_);
if (lean_obj_tag(v___x_6570_) == 0)
{
lean_object* v___x_6572_; uint8_t v_isShared_6573_; uint8_t v_isSharedCheck_6578_; 
v_isSharedCheck_6578_ = !lean_is_exclusive(v___x_6570_);
if (v_isSharedCheck_6578_ == 0)
{
lean_object* v_unused_6579_; 
v_unused_6579_ = lean_ctor_get(v___x_6570_, 0);
lean_dec(v_unused_6579_);
v___x_6572_ = v___x_6570_;
v_isShared_6573_ = v_isSharedCheck_6578_;
goto v_resetjp_6571_;
}
else
{
lean_dec(v___x_6570_);
v___x_6572_ = lean_box(0);
v_isShared_6573_ = v_isSharedCheck_6578_;
goto v_resetjp_6571_;
}
v_resetjp_6571_:
{
lean_object* v___x_6574_; lean_object* v___x_6576_; 
v___x_6574_ = lean_box(v_didChange_6553_);
if (v_isShared_6573_ == 0)
{
lean_ctor_set(v___x_6572_, 0, v___x_6574_);
v___x_6576_ = v___x_6572_;
goto v_reusejp_6575_;
}
else
{
lean_object* v_reuseFailAlloc_6577_; 
v_reuseFailAlloc_6577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6577_, 0, v___x_6574_);
v___x_6576_ = v_reuseFailAlloc_6577_;
goto v_reusejp_6575_;
}
v_reusejp_6575_:
{
return v___x_6576_;
}
}
}
else
{
lean_object* v_a_6580_; lean_object* v___x_6582_; uint8_t v_isShared_6583_; uint8_t v_isSharedCheck_6587_; 
v_a_6580_ = lean_ctor_get(v___x_6570_, 0);
v_isSharedCheck_6587_ = !lean_is_exclusive(v___x_6570_);
if (v_isSharedCheck_6587_ == 0)
{
v___x_6582_ = v___x_6570_;
v_isShared_6583_ = v_isSharedCheck_6587_;
goto v_resetjp_6581_;
}
else
{
lean_inc(v_a_6580_);
lean_dec(v___x_6570_);
v___x_6582_ = lean_box(0);
v_isShared_6583_ = v_isSharedCheck_6587_;
goto v_resetjp_6581_;
}
v_resetjp_6581_:
{
lean_object* v___x_6585_; 
if (v_isShared_6583_ == 0)
{
v___x_6585_ = v___x_6582_;
goto v_reusejp_6584_;
}
else
{
lean_object* v_reuseFailAlloc_6586_; 
v_reuseFailAlloc_6586_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6586_, 0, v_a_6580_);
v___x_6585_ = v_reuseFailAlloc_6586_;
goto v_reusejp_6584_;
}
v_reusejp_6584_:
{
return v___x_6585_;
}
}
}
}
}
}
else
{
lean_object* v_toCold_6588_; lean_object* v_options_6589_; uint8_t v_hasTrace_6590_; 
lean_del_object(v___x_6549_);
v_toCold_6588_ = lean_ctor_get(v_a_6527_, 0);
v_options_6589_ = lean_ctor_get(v_toCold_6588_, 2);
v_hasTrace_6590_ = lean_ctor_get_uint8(v_options_6589_, sizeof(void*)*1);
if (v_hasTrace_6590_ == 0)
{
goto _start;
}
else
{
lean_object* v_inheritedTraceOptions_6592_; lean_object* v___x_6593_; lean_object* v___x_6594_; uint8_t v___x_6595_; 
v_inheritedTraceOptions_6592_ = lean_ctor_get(v_toCold_6588_, 11);
v___x_6593_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__25));
v___x_6594_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_pushHyp___closed__28);
v___x_6595_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6592_, v_options_6589_, v___x_6594_);
if (v___x_6595_ == 0)
{
goto _start;
}
else
{
lean_object* v___x_6597_; lean_object* v___x_6598_; 
v___x_6597_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__4, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__4_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___closed__4);
v___x_6598_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg(v___x_6593_, v___x_6597_, v_a_6525_, v_a_6526_, v_a_6527_, v_a_6528_);
if (lean_obj_tag(v___x_6598_) == 0)
{
lean_dec_ref_known(v___x_6598_, 1);
goto _start;
}
else
{
lean_object* v_a_6600_; lean_object* v___x_6602_; uint8_t v_isShared_6603_; uint8_t v_isSharedCheck_6607_; 
v_a_6600_ = lean_ctor_get(v___x_6598_, 0);
v_isSharedCheck_6607_ = !lean_is_exclusive(v___x_6598_);
if (v_isSharedCheck_6607_ == 0)
{
v___x_6602_ = v___x_6598_;
v_isShared_6603_ = v_isSharedCheck_6607_;
goto v_resetjp_6601_;
}
else
{
lean_inc(v_a_6600_);
lean_dec(v___x_6598_);
v___x_6602_ = lean_box(0);
v_isShared_6603_ = v_isSharedCheck_6607_;
goto v_resetjp_6601_;
}
v_resetjp_6601_:
{
lean_object* v___x_6605_; 
if (v_isShared_6603_ == 0)
{
v___x_6605_ = v___x_6602_;
goto v_reusejp_6604_;
}
else
{
lean_object* v_reuseFailAlloc_6606_; 
v_reuseFailAlloc_6606_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6606_, 0, v_a_6600_);
v___x_6605_ = v_reuseFailAlloc_6606_;
goto v_reusejp_6604_;
}
v_reusejp_6604_:
{
return v___x_6605_;
}
}
}
}
}
}
}
else
{
lean_object* v_val_6608_; lean_object* v___x_6610_; 
v_val_6608_ = lean_ctor_get(v_fst_6551_, 0);
lean_inc(v_val_6608_);
lean_dec_ref_known(v_fst_6551_, 1);
if (v_isShared_6550_ == 0)
{
lean_ctor_set(v___x_6549_, 0, v_val_6608_);
v___x_6610_ = v___x_6549_;
goto v_reusejp_6609_;
}
else
{
lean_object* v_reuseFailAlloc_6611_; 
v_reuseFailAlloc_6611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6611_, 0, v_val_6608_);
v___x_6610_ = v_reuseFailAlloc_6611_;
goto v_reusejp_6609_;
}
v_reusejp_6609_:
{
return v___x_6610_;
}
}
}
}
else
{
lean_object* v_a_6613_; lean_object* v___x_6615_; uint8_t v_isShared_6616_; uint8_t v_isSharedCheck_6620_; 
v_a_6613_ = lean_ctor_get(v___x_6546_, 0);
v_isSharedCheck_6620_ = !lean_is_exclusive(v___x_6546_);
if (v_isSharedCheck_6620_ == 0)
{
v___x_6615_ = v___x_6546_;
v_isShared_6616_ = v_isSharedCheck_6620_;
goto v_resetjp_6614_;
}
else
{
lean_inc(v_a_6613_);
lean_dec(v___x_6546_);
v___x_6615_ = lean_box(0);
v_isShared_6616_ = v_isSharedCheck_6620_;
goto v_resetjp_6614_;
}
v_resetjp_6614_:
{
lean_object* v___x_6618_; 
if (v_isShared_6616_ == 0)
{
v___x_6618_ = v___x_6615_;
goto v_reusejp_6617_;
}
else
{
lean_object* v_reuseFailAlloc_6619_; 
v_reuseFailAlloc_6619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6619_, 0, v_a_6613_);
v___x_6618_ = v_reuseFailAlloc_6619_;
goto v_reusejp_6617_;
}
v_reusejp_6617_:
{
return v___x_6618_;
}
}
}
}
}
}
else
{
lean_object* v_a_6623_; lean_object* v___x_6625_; uint8_t v_isShared_6626_; uint8_t v_isSharedCheck_6630_; 
v_a_6623_ = lean_ctor_get(v___x_6531_, 0);
v_isSharedCheck_6630_ = !lean_is_exclusive(v___x_6531_);
if (v_isSharedCheck_6630_ == 0)
{
v___x_6625_ = v___x_6531_;
v_isShared_6626_ = v_isSharedCheck_6630_;
goto v_resetjp_6624_;
}
else
{
lean_inc(v_a_6623_);
lean_dec(v___x_6531_);
v___x_6625_ = lean_box(0);
v_isShared_6626_ = v_isSharedCheck_6630_;
goto v_resetjp_6624_;
}
v_resetjp_6624_:
{
lean_object* v___x_6628_; 
if (v_isShared_6626_ == 0)
{
v___x_6628_ = v___x_6625_;
goto v_reusejp_6627_;
}
else
{
lean_object* v_reuseFailAlloc_6629_; 
v_reuseFailAlloc_6629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6629_, 0, v_a_6623_);
v___x_6628_ = v_reuseFailAlloc_6629_;
goto v_reusejp_6627_;
}
v_reusejp_6627_:
{
return v___x_6628_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go___boxed(lean_object* v_passes_6631_, lean_object* v_a_6632_, lean_object* v_a_6633_, lean_object* v_a_6634_, lean_object* v_a_6635_, lean_object* v_a_6636_, lean_object* v_a_6637_, lean_object* v_a_6638_, lean_object* v_a_6639_, lean_object* v_a_6640_, lean_object* v_a_6641_, lean_object* v_a_6642_, lean_object* v_a_6643_){
_start:
{
lean_object* v_res_6644_; 
v_res_6644_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go(v_passes_6631_, v_a_6632_, v_a_6633_, v_a_6634_, v_a_6635_, v_a_6636_, v_a_6637_, v_a_6638_, v_a_6639_, v_a_6640_, v_a_6641_, v_a_6642_);
lean_dec(v_a_6642_);
lean_dec_ref(v_a_6641_);
lean_dec(v_a_6640_);
lean_dec_ref(v_a_6639_);
lean_dec(v_a_6638_);
lean_dec_ref(v_a_6637_);
lean_dec(v_a_6636_);
lean_dec_ref(v_a_6635_);
lean_dec(v_a_6634_);
lean_dec(v_a_6633_);
lean_dec_ref(v_a_6632_);
lean_dec(v_passes_6631_);
return v_res_6644_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0(lean_object* v_cls_6645_, lean_object* v_msg_6646_, lean_object* v___y_6647_, lean_object* v___y_6648_, lean_object* v___y_6649_, lean_object* v___y_6650_, lean_object* v___y_6651_, lean_object* v___y_6652_, lean_object* v___y_6653_, lean_object* v___y_6654_, lean_object* v___y_6655_, lean_object* v___y_6656_, lean_object* v___y_6657_){
_start:
{
lean_object* v___x_6659_; 
v___x_6659_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___redArg(v_cls_6645_, v_msg_6646_, v___y_6654_, v___y_6655_, v___y_6656_, v___y_6657_);
return v___x_6659_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0___boxed(lean_object* v_cls_6660_, lean_object* v_msg_6661_, lean_object* v___y_6662_, lean_object* v___y_6663_, lean_object* v___y_6664_, lean_object* v___y_6665_, lean_object* v___y_6666_, lean_object* v___y_6667_, lean_object* v___y_6668_, lean_object* v___y_6669_, lean_object* v___y_6670_, lean_object* v___y_6671_, lean_object* v___y_6672_, lean_object* v___y_6673_){
_start:
{
lean_object* v_res_6674_; 
v_res_6674_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__0(v_cls_6660_, v_msg_6661_, v___y_6662_, v___y_6663_, v___y_6664_, v___y_6665_, v___y_6666_, v___y_6667_, v___y_6668_, v___y_6669_, v___y_6670_, v___y_6671_, v___y_6672_);
lean_dec(v___y_6672_);
lean_dec_ref(v___y_6671_);
lean_dec(v___y_6670_);
lean_dec_ref(v___y_6669_);
lean_dec(v___y_6668_);
lean_dec_ref(v___y_6667_);
lean_dec(v___y_6666_);
lean_dec_ref(v___y_6665_);
lean_dec(v___y_6664_);
lean_dec(v___y_6663_);
lean_dec_ref(v___y_6662_);
return v_res_6674_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4(lean_object* v_00_u03b1_6675_, lean_object* v_x_6676_, lean_object* v___y_6677_, lean_object* v___y_6678_, lean_object* v___y_6679_, lean_object* v___y_6680_, lean_object* v___y_6681_, lean_object* v___y_6682_, lean_object* v___y_6683_, lean_object* v___y_6684_, lean_object* v___y_6685_, lean_object* v___y_6686_, lean_object* v___y_6687_){
_start:
{
lean_object* v___x_6689_; 
v___x_6689_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___redArg(v_x_6676_);
return v___x_6689_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4___boxed(lean_object* v_00_u03b1_6690_, lean_object* v_x_6691_, lean_object* v___y_6692_, lean_object* v___y_6693_, lean_object* v___y_6694_, lean_object* v___y_6695_, lean_object* v___y_6696_, lean_object* v___y_6697_, lean_object* v___y_6698_, lean_object* v___y_6699_, lean_object* v___y_6700_, lean_object* v___y_6701_, lean_object* v___y_6702_, lean_object* v___y_6703_){
_start:
{
lean_object* v_res_6704_; 
v_res_6704_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__4(v_00_u03b1_6690_, v_x_6691_, v___y_6692_, v___y_6693_, v___y_6694_, v___y_6695_, v___y_6696_, v___y_6697_, v___y_6698_, v___y_6699_, v___y_6700_, v___y_6701_, v___y_6702_);
lean_dec(v___y_6702_);
lean_dec_ref(v___y_6701_);
lean_dec(v___y_6700_);
lean_dec_ref(v___y_6699_);
lean_dec(v___y_6698_);
lean_dec_ref(v___y_6697_);
lean_dec(v___y_6696_);
lean_dec_ref(v___y_6695_);
lean_dec(v___y_6694_);
lean_dec(v___y_6693_);
lean_dec_ref(v___y_6692_);
return v_res_6704_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4(lean_object* v_as_6705_, lean_object* v_as_x27_6706_, lean_object* v_b_6707_, lean_object* v_a_6708_, lean_object* v___y_6709_, lean_object* v___y_6710_, lean_object* v___y_6711_, lean_object* v___y_6712_, lean_object* v___y_6713_, lean_object* v___y_6714_, lean_object* v___y_6715_, lean_object* v___y_6716_, lean_object* v___y_6717_, lean_object* v___y_6718_, lean_object* v___y_6719_){
_start:
{
lean_object* v___x_6721_; 
v___x_6721_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___redArg(v_as_x27_6706_, v_b_6707_, v___y_6709_, v___y_6710_, v___y_6711_, v___y_6712_, v___y_6713_, v___y_6714_, v___y_6715_, v___y_6716_, v___y_6717_, v___y_6718_, v___y_6719_);
return v___x_6721_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4___boxed(lean_object* v_as_6722_, lean_object* v_as_x27_6723_, lean_object* v_b_6724_, lean_object* v_a_6725_, lean_object* v___y_6726_, lean_object* v___y_6727_, lean_object* v___y_6728_, lean_object* v___y_6729_, lean_object* v___y_6730_, lean_object* v___y_6731_, lean_object* v___y_6732_, lean_object* v___y_6733_, lean_object* v___y_6734_, lean_object* v___y_6735_, lean_object* v___y_6736_, lean_object* v___y_6737_){
_start:
{
lean_object* v_res_6738_; 
v_res_6738_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__4(v_as_6722_, v_as_x27_6723_, v_b_6724_, v_a_6725_, v___y_6726_, v___y_6727_, v___y_6728_, v___y_6729_, v___y_6730_, v___y_6731_, v___y_6732_, v___y_6733_, v___y_6734_, v___y_6735_, v___y_6736_);
lean_dec(v___y_6736_);
lean_dec_ref(v___y_6735_);
lean_dec(v___y_6734_);
lean_dec_ref(v___y_6733_);
lean_dec(v___y_6732_);
lean_dec_ref(v___y_6731_);
lean_dec(v___y_6730_);
lean_dec_ref(v___y_6729_);
lean_dec(v___y_6728_);
lean_dec(v___y_6727_);
lean_dec_ref(v___y_6726_);
lean_dec(v_as_x27_6723_);
lean_dec(v_as_6722_);
return v_res_6738_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3(lean_object* v_oldTraces_6739_, lean_object* v_data_6740_, lean_object* v_ref_6741_, lean_object* v_msg_6742_, lean_object* v___y_6743_, lean_object* v___y_6744_, lean_object* v___y_6745_, lean_object* v___y_6746_, lean_object* v___y_6747_, lean_object* v___y_6748_, lean_object* v___y_6749_, lean_object* v___y_6750_, lean_object* v___y_6751_, lean_object* v___y_6752_, lean_object* v___y_6753_){
_start:
{
lean_object* v___x_6755_; 
v___x_6755_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___redArg(v_oldTraces_6739_, v_data_6740_, v_ref_6741_, v_msg_6742_, v___y_6750_, v___y_6751_, v___y_6752_, v___y_6753_);
return v___x_6755_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3___boxed(lean_object* v_oldTraces_6756_, lean_object* v_data_6757_, lean_object* v_ref_6758_, lean_object* v_msg_6759_, lean_object* v___y_6760_, lean_object* v___y_6761_, lean_object* v___y_6762_, lean_object* v___y_6763_, lean_object* v___y_6764_, lean_object* v___y_6765_, lean_object* v___y_6766_, lean_object* v___y_6767_, lean_object* v___y_6768_, lean_object* v___y_6769_, lean_object* v___y_6770_, lean_object* v___y_6771_){
_start:
{
lean_object* v_res_6772_; 
v_res_6772_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go_spec__3_spec__3(v_oldTraces_6756_, v_data_6757_, v_ref_6758_, v_msg_6759_, v___y_6760_, v___y_6761_, v___y_6762_, v___y_6763_, v___y_6764_, v___y_6765_, v___y_6766_, v___y_6767_, v___y_6768_, v___y_6769_, v___y_6770_);
lean_dec(v___y_6770_);
lean_dec_ref(v___y_6769_);
lean_dec(v___y_6768_);
lean_dec_ref(v___y_6767_);
lean_dec(v___y_6766_);
lean_dec_ref(v___y_6765_);
lean_dec(v___y_6764_);
lean_dec_ref(v___y_6763_);
lean_dec(v___y_6762_);
lean_dec(v___y_6761_);
lean_dec_ref(v___y_6760_);
return v_res_6772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline(lean_object* v_passes_6773_, lean_object* v_a_6774_, lean_object* v_a_6775_, lean_object* v_a_6776_, lean_object* v_a_6777_, lean_object* v_a_6778_, lean_object* v_a_6779_, lean_object* v_a_6780_, lean_object* v_a_6781_, lean_object* v_a_6782_, lean_object* v_a_6783_, lean_object* v_a_6784_){
_start:
{
lean_object* v___x_6786_; 
v___x_6786_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_Basic_0__Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline_go(v_passes_6773_, v_a_6774_, v_a_6775_, v_a_6776_, v_a_6777_, v_a_6778_, v_a_6779_, v_a_6780_, v_a_6781_, v_a_6782_, v_a_6783_, v_a_6784_);
if (lean_obj_tag(v___x_6786_) == 0)
{
lean_object* v_a_6787_; lean_object* v___x_6788_; lean_object* v___x_6790_; uint8_t v_isShared_6791_; uint8_t v_isSharedCheck_6795_; 
v_a_6787_ = lean_ctor_get(v___x_6786_, 0);
lean_inc(v_a_6787_);
lean_dec_ref_known(v___x_6786_, 1);
v___x_6788_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dropPassCaches___redArg(v_a_6774_, v_a_6775_);
v_isSharedCheck_6795_ = !lean_is_exclusive(v___x_6788_);
if (v_isSharedCheck_6795_ == 0)
{
lean_object* v_unused_6796_; 
v_unused_6796_ = lean_ctor_get(v___x_6788_, 0);
lean_dec(v_unused_6796_);
v___x_6790_ = v___x_6788_;
v_isShared_6791_ = v_isSharedCheck_6795_;
goto v_resetjp_6789_;
}
else
{
lean_dec(v___x_6788_);
v___x_6790_ = lean_box(0);
v_isShared_6791_ = v_isSharedCheck_6795_;
goto v_resetjp_6789_;
}
v_resetjp_6789_:
{
lean_object* v___x_6793_; 
if (v_isShared_6791_ == 0)
{
lean_ctor_set(v___x_6790_, 0, v_a_6787_);
v___x_6793_ = v___x_6790_;
goto v_reusejp_6792_;
}
else
{
lean_object* v_reuseFailAlloc_6794_; 
v_reuseFailAlloc_6794_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6794_, 0, v_a_6787_);
v___x_6793_ = v_reuseFailAlloc_6794_;
goto v_reusejp_6792_;
}
v_reusejp_6792_:
{
return v___x_6793_;
}
}
}
else
{
return v___x_6786_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline___boxed(lean_object* v_passes_6797_, lean_object* v_a_6798_, lean_object* v_a_6799_, lean_object* v_a_6800_, lean_object* v_a_6801_, lean_object* v_a_6802_, lean_object* v_a_6803_, lean_object* v_a_6804_, lean_object* v_a_6805_, lean_object* v_a_6806_, lean_object* v_a_6807_, lean_object* v_a_6808_, lean_object* v_a_6809_){
_start:
{
lean_object* v_res_6810_; 
v_res_6810_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline(v_passes_6797_, v_a_6798_, v_a_6799_, v_a_6800_, v_a_6801_, v_a_6802_, v_a_6803_, v_a_6804_, v_a_6805_, v_a_6806_, v_a_6807_, v_a_6808_);
lean_dec(v_a_6808_);
lean_dec_ref(v_a_6807_);
lean_dec(v_a_6806_);
lean_dec_ref(v_a_6805_);
lean_dec(v_a_6804_);
lean_dec_ref(v_a_6803_);
lean_dec(v_a_6802_);
lean_dec_ref(v_a_6801_);
lean_dec(v_a_6800_);
lean_dec(v_a_6799_);
lean_dec_ref(v_a_6798_);
lean_dec(v_passes_6797_);
return v_res_6810_;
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
