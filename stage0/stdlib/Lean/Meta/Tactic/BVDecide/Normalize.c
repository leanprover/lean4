// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.Normalize
// Imports: public import Lean.Meta.Tactic.BVDecide.Normalize.Basic public import Lean.Meta.Tactic.BVDecide.Normalize.ApplyControlFlow public import Lean.Meta.Tactic.BVDecide.Normalize.Simproc public import Lean.Meta.Tactic.BVDecide.Normalize.Rewrite public import Lean.Meta.Tactic.BVDecide.Normalize.AndFlatten public import Lean.Meta.Tactic.BVDecide.Normalize.EmbeddedConstraint public import Lean.Meta.Tactic.BVDecide.Normalize.AC public import Lean.Meta.Tactic.BVDecide.Normalize.Structures public import Lean.Meta.Tactic.BVDecide.Normalize.IntToBitVec public import Lean.Meta.Tactic.BVDecide.Normalize.Enums public import Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis public import Lean.Meta.Tactic.BVDecide.Normalize.ShortCircuit public import Lean.Meta.Tactic.BVDecide.Normalize.Reduction public import Lean.Meta.Tactic.BVDecide.Normalize.CollectHyps public import Lean.Meta.Tactic.BVDecide.EPR.Pass import Lean.Meta.Sym.Util import Lean.Meta.Sym.AbstractS import Lean.Meta.Sym.Intro import Lean.Meta.Sym.Grind import Lean.Meta.Tactic.Grind.BVDecide.Types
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
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
double lean_float_of_nat(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_get_num_heartbeats();
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_div(double, double);
lean_object* lean_io_mono_nanos_now();
extern lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass;
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_andFlatteningPass;
extern lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass;
extern lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass;
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_shortCircuitPass;
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_intToBitVecPass;
extern lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_enumsPass;
extern lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_structuresPass;
extern lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_eprDetectPass;
extern lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_reductionPass;
extern lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_typeAnalysisPass;
uint8_t l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_isPush(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
extern lean_object* l_Lean_Meta_Grind_BVDecide_bvExt;
lean_object* l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_BVDecide_getCaches___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isTrue(lean_object*);
lean_object* l_Lean_Meta_Sym_mkForallFVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__3;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__4_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0;
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Meta.Tactic.BVDecide.Normalize"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 124, .m_capacity = 124, .m_length = 123, .m_data = "_private.Lean.Meta.Tactic.BVDecide.Normalize.0.Lean.Meta.Tactic.BVDecide.Normalize.normalizeEprQuantifiers.normalizeEprFact"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "assertion violation: xs.size == 2 * n\n      "};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "bv"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "epr"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__6_value),LEAN_SCALAR_PTR_LITERAL(139, 41, 106, 94, 234, 34, 111, 146)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(98, 19, 168, 128, 92, 3, 227, 120)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__9_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__10_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "normalized quantified fact: "};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__12_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__13;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mp"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__14_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__16_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__15_value),LEAN_SCALAR_PTR_LITERAL(183, 66, 254, 161, 210, 133, 94, 78)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__16_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__17;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__18;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__19;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Normalizing quantified facts"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___boxed(lean_object**);
static const lean_array_object l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___boxed(lean_object**);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Running pass: "};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0___boxed(lean_object**);
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__6_value),LEAN_SCALAR_PTR_LITERAL(139, 41, 106, 94, 234, 34, 111, 146)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Running preprocessing pipeline"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Preprocessing goal"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__0_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_box(0);
v___x_2_ = l_Lean_Meta_Tactic_BVDecide_Normalize_embeddedConstraintPass;
v___x_3_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3_, 0, v___x_2_);
lean_ctor_set(v___x_3_, 1, v___x_1_);
return v___x_3_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__1(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_box(0);
v___x_5_ = l_Lean_Meta_Tactic_BVDecide_Normalize_andFlatteningPass;
v___x_6_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
lean_ctor_set(v___x_6_, 1, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__2(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v_passPipeline_9_; 
v___x_7_ = lean_box(0);
v___x_8_ = l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass;
v_passPipeline_9_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_passPipeline_9_, 0, v___x_8_);
lean_ctor_set(v_passPipeline_9_, 1, v___x_7_);
return v_passPipeline_9_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__3(void){
_start:
{
lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_10_ = lean_box(0);
v___x_11_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvAcNormalizePass;
v___x_12_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_12_, 0, v___x_11_);
lean_ctor_set(v___x_12_, 1, v___x_10_);
return v___x_12_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__4(void){
_start:
{
lean_object* v___x_13_; lean_object* v_passPipeline_14_; lean_object* v___x_15_; 
v___x_13_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__3, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__3_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__3);
v_passPipeline_14_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__2);
v___x_15_ = l_List_appendTR___redArg(v_passPipeline_14_, v___x_13_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg(lean_object* v_a_16_){
_start:
{
lean_object* v_config_18_; uint8_t v_acNf_19_; uint8_t v_andFlattening_20_; uint8_t v_embeddedConstraintSubst_21_; lean_object* v_passPipeline_23_; lean_object* v_passPipeline_29_; lean_object* v_passPipeline_32_; 
v_config_18_ = lean_ctor_get(v_a_16_, 0);
v_acNf_19_ = lean_ctor_get_uint8(v_config_18_, sizeof(void*)*3 + 2);
v_andFlattening_20_ = lean_ctor_get_uint8(v_config_18_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_21_ = lean_ctor_get_uint8(v_config_18_, sizeof(void*)*3 + 4);
v_passPipeline_32_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__2);
if (v_acNf_19_ == 0)
{
v_passPipeline_29_ = v_passPipeline_32_;
goto v___jp_28_;
}
else
{
lean_object* v___x_33_; 
v___x_33_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__4, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__4_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__4);
v_passPipeline_29_ = v___x_33_;
goto v___jp_28_;
}
v___jp_22_:
{
if (v_embeddedConstraintSubst_21_ == 0)
{
lean_object* v___x_24_; 
v___x_24_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_24_, 0, v_passPipeline_23_);
return v___x_24_;
}
else
{
lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; 
v___x_25_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__0);
v___x_26_ = l_List_appendTR___redArg(v_passPipeline_23_, v___x_25_);
v___x_27_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_27_, 0, v___x_26_);
return v___x_27_;
}
}
v___jp_28_:
{
if (v_embeddedConstraintSubst_21_ == 0)
{
lean_inc(v_passPipeline_29_);
v_passPipeline_23_ = v_passPipeline_29_;
goto v___jp_22_;
}
else
{
if (v_andFlattening_20_ == 0)
{
lean_inc(v_passPipeline_29_);
v_passPipeline_23_ = v_passPipeline_29_;
goto v___jp_22_;
}
else
{
lean_object* v___x_30_; lean_object* v___x_31_; 
v___x_30_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__1);
lean_inc(v_passPipeline_29_);
v___x_31_ = l_List_appendTR___redArg(v_passPipeline_29_, v___x_30_);
v_passPipeline_23_ = v___x_31_;
goto v___jp_22_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___boxed(lean_object* v_a_34_, lean_object* v_a_35_){
_start:
{
lean_object* v_res_36_; 
v_res_36_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg(v_a_34_);
lean_dec_ref(v_a_34_);
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline(lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg(v_a_37_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___boxed(lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline(v_a_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_);
lean_dec(v_a_60_);
lean_dec_ref(v_a_59_);
lean_dec(v_a_58_);
lean_dec_ref(v_a_57_);
lean_dec(v_a_56_);
lean_dec_ref(v_a_55_);
lean_dec(v_a_54_);
lean_dec_ref(v_a_53_);
lean_dec(v_a_52_);
lean_dec(v_a_51_);
lean_dec_ref(v_a_50_);
return v_res_62_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg___lam__0(lean_object* v_x_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_){
_start:
{
lean_object* v___x_74_; 
lean_inc(v___y_68_);
lean_inc_ref(v___y_67_);
lean_inc(v___y_66_);
lean_inc_ref(v___y_65_);
lean_inc(v___y_64_);
v___x_74_ = lean_apply_10(v_x_63_, v___y_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_, v___y_71_, v___y_72_, lean_box(0));
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg___lam__0___boxed(lean_object* v_x_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg___lam__0(v_x_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_, v___y_84_);
lean_dec(v___y_80_);
lean_dec_ref(v___y_79_);
lean_dec(v___y_78_);
lean_dec_ref(v___y_77_);
lean_dec(v___y_76_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg(lean_object* v_mvarId_87_, lean_object* v_x_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_){
_start:
{
lean_object* v___f_99_; lean_object* v___x_100_; 
lean_inc(v___y_93_);
lean_inc_ref(v___y_92_);
lean_inc(v___y_91_);
lean_inc_ref(v___y_90_);
lean_inc(v___y_89_);
v___f_99_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_99_, 0, v_x_88_);
lean_closure_set(v___f_99_, 1, v___y_89_);
lean_closure_set(v___f_99_, 2, v___y_90_);
lean_closure_set(v___f_99_, 3, v___y_91_);
lean_closure_set(v___f_99_, 4, v___y_92_);
lean_closure_set(v___f_99_, 5, v___y_93_);
v___x_100_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_87_, v___f_99_, v___y_94_, v___y_95_, v___y_96_, v___y_97_);
if (lean_obj_tag(v___x_100_) == 0)
{
return v___x_100_;
}
else
{
lean_object* v_a_101_; lean_object* v___x_103_; uint8_t v_isShared_104_; uint8_t v_isSharedCheck_108_; 
v_a_101_ = lean_ctor_get(v___x_100_, 0);
v_isSharedCheck_108_ = !lean_is_exclusive(v___x_100_);
if (v_isSharedCheck_108_ == 0)
{
v___x_103_ = v___x_100_;
v_isShared_104_ = v_isSharedCheck_108_;
goto v_resetjp_102_;
}
else
{
lean_inc(v_a_101_);
lean_dec(v___x_100_);
v___x_103_ = lean_box(0);
v_isShared_104_ = v_isSharedCheck_108_;
goto v_resetjp_102_;
}
v_resetjp_102_:
{
lean_object* v___x_106_; 
if (v_isShared_104_ == 0)
{
v___x_106_ = v___x_103_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_107_; 
v_reuseFailAlloc_107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_107_, 0, v_a_101_);
v___x_106_ = v_reuseFailAlloc_107_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
return v___x_106_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg___boxed(lean_object* v_mvarId_109_, lean_object* v_x_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_){
_start:
{
lean_object* v_res_121_; 
v_res_121_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg(v_mvarId_109_, v_x_110_, v___y_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_, v___y_116_, v___y_117_, v___y_118_, v___y_119_);
lean_dec(v___y_119_);
lean_dec_ref(v___y_118_);
lean_dec(v___y_117_);
lean_dec_ref(v___y_116_);
lean_dec(v___y_115_);
lean_dec_ref(v___y_114_);
lean_dec(v___y_113_);
lean_dec_ref(v___y_112_);
lean_dec(v___y_111_);
return v_res_121_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0(lean_object* v_00_u03b1_122_, lean_object* v_mvarId_123_, lean_object* v_x_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg(v_mvarId_123_, v_x_124_, v___y_125_, v___y_126_, v___y_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___boxed(lean_object* v_00_u03b1_136_, lean_object* v_mvarId_137_, lean_object* v_x_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_){
_start:
{
lean_object* v_res_149_; 
v_res_149_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0(v_00_u03b1_136_, v_mvarId_137_, v_x_138_, v___y_139_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_, v___y_145_, v___y_146_, v___y_147_);
lean_dec(v___y_147_);
lean_dec_ref(v___y_146_);
lean_dec(v___y_145_);
lean_dec_ref(v___y_144_);
lean_dec(v___y_143_);
lean_dec_ref(v___y_142_);
lean_dec(v___y_141_);
lean_dec_ref(v___y_140_);
lean_dec(v___y_139_);
return v_res_149_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__0(lean_object* v_caches_150_, lean_object* v_x_151_){
_start:
{
lean_inc_ref(v_caches_150_);
return v_caches_150_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__0___boxed(lean_object* v_caches_152_, lean_object* v_x_153_){
_start:
{
lean_object* v_res_154_; 
v_res_154_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__0(v_caches_152_, v_x_153_);
lean_dec_ref(v_x_153_);
lean_dec_ref(v_caches_152_);
return v_res_154_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__1(lean_object* v_goal_155_, lean_object* v___f_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_){
_start:
{
lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_167_ = lean_st_mk_ref(v_goal_155_);
v___x_168_ = l_Lean_Meta_Grind_BVDecide_bvExt;
v___x_169_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_168_, v___f_156_, v___x_167_);
if (lean_obj_tag(v___x_169_) == 0)
{
lean_object* v_a_170_; lean_object* v___x_172_; uint8_t v_isShared_173_; uint8_t v_isSharedCheck_179_; 
v_a_170_ = lean_ctor_get(v___x_169_, 0);
v_isSharedCheck_179_ = !lean_is_exclusive(v___x_169_);
if (v_isSharedCheck_179_ == 0)
{
v___x_172_ = v___x_169_;
v_isShared_173_ = v_isSharedCheck_179_;
goto v_resetjp_171_;
}
else
{
lean_inc(v_a_170_);
lean_dec(v___x_169_);
v___x_172_ = lean_box(0);
v_isShared_173_ = v_isSharedCheck_179_;
goto v_resetjp_171_;
}
v_resetjp_171_:
{
lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_177_; 
v___x_174_ = lean_st_ref_get(v___x_167_);
lean_dec(v___x_167_);
v___x_175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_175_, 0, v_a_170_);
lean_ctor_set(v___x_175_, 1, v___x_174_);
if (v_isShared_173_ == 0)
{
lean_ctor_set(v___x_172_, 0, v___x_175_);
v___x_177_ = v___x_172_;
goto v_reusejp_176_;
}
else
{
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v___x_175_);
v___x_177_ = v_reuseFailAlloc_178_;
goto v_reusejp_176_;
}
v_reusejp_176_:
{
return v___x_177_;
}
}
}
else
{
lean_object* v_a_180_; lean_object* v___x_182_; uint8_t v_isShared_183_; uint8_t v_isSharedCheck_187_; 
lean_dec(v___x_167_);
v_a_180_ = lean_ctor_get(v___x_169_, 0);
v_isSharedCheck_187_ = !lean_is_exclusive(v___x_169_);
if (v_isSharedCheck_187_ == 0)
{
v___x_182_ = v___x_169_;
v_isShared_183_ = v_isSharedCheck_187_;
goto v_resetjp_181_;
}
else
{
lean_inc(v_a_180_);
lean_dec(v___x_169_);
v___x_182_ = lean_box(0);
v_isShared_183_ = v_isSharedCheck_187_;
goto v_resetjp_181_;
}
v_resetjp_181_:
{
lean_object* v___x_185_; 
if (v_isShared_183_ == 0)
{
v___x_185_ = v___x_182_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v_a_180_);
v___x_185_ = v_reuseFailAlloc_186_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
return v___x_185_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__1___boxed(lean_object* v_goal_188_, lean_object* v___f_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_){
_start:
{
lean_object* v_res_200_; 
v_res_200_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__1(v_goal_188_, v___f_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_, v___y_196_, v___y_197_, v___y_198_);
lean_dec(v___y_198_);
lean_dec_ref(v___y_197_);
lean_dec(v___y_196_);
lean_dec_ref(v___y_195_);
lean_dec(v___y_194_);
lean_dec_ref(v___y_193_);
lean_dec(v___y_192_);
lean_dec_ref(v___y_191_);
lean_dec(v___y_190_);
return v_res_200_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__2(lean_object* v_goal_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_){
_start:
{
lean_object* v___x_212_; lean_object* v___x_213_; 
v___x_212_ = lean_st_mk_ref(v_goal_201_);
v___x_213_ = l_Lean_Meta_Grind_BVDecide_getCaches___redArg(v___x_212_, v___y_209_);
if (lean_obj_tag(v___x_213_) == 0)
{
lean_object* v_a_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_223_; 
v_a_214_ = lean_ctor_get(v___x_213_, 0);
v_isSharedCheck_223_ = !lean_is_exclusive(v___x_213_);
if (v_isSharedCheck_223_ == 0)
{
v___x_216_ = v___x_213_;
v_isShared_217_ = v_isSharedCheck_223_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_a_214_);
lean_dec(v___x_213_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_223_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_221_; 
v___x_218_ = lean_st_ref_get(v___x_212_);
lean_dec(v___x_212_);
v___x_219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_219_, 0, v_a_214_);
lean_ctor_set(v___x_219_, 1, v___x_218_);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 0, v___x_219_);
v___x_221_ = v___x_216_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v___x_219_);
v___x_221_ = v_reuseFailAlloc_222_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
return v___x_221_;
}
}
}
else
{
lean_object* v_a_224_; lean_object* v___x_226_; uint8_t v_isShared_227_; uint8_t v_isSharedCheck_231_; 
lean_dec(v___x_212_);
v_a_224_ = lean_ctor_get(v___x_213_, 0);
v_isSharedCheck_231_ = !lean_is_exclusive(v___x_213_);
if (v_isSharedCheck_231_ == 0)
{
v___x_226_ = v___x_213_;
v_isShared_227_ = v_isSharedCheck_231_;
goto v_resetjp_225_;
}
else
{
lean_inc(v_a_224_);
lean_dec(v___x_213_);
v___x_226_ = lean_box(0);
v_isShared_227_ = v_isSharedCheck_231_;
goto v_resetjp_225_;
}
v_resetjp_225_:
{
lean_object* v___x_229_; 
if (v_isShared_227_ == 0)
{
v___x_229_ = v___x_226_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_230_; 
v_reuseFailAlloc_230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_230_, 0, v_a_224_);
v___x_229_ = v_reuseFailAlloc_230_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
return v___x_229_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__2___boxed(lean_object* v_goal_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_){
_start:
{
lean_object* v_res_243_; 
v_res_243_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__2(v_goal_232_, v___y_233_, v___y_234_, v___y_235_, v___y_236_, v___y_237_, v___y_238_, v___y_239_, v___y_240_, v___y_241_);
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
lean_dec(v___y_239_);
lean_dec_ref(v___y_238_);
lean_dec(v___y_237_);
lean_dec_ref(v___y_236_);
lean_dec(v___y_235_);
lean_dec_ref(v___y_234_);
lean_dec(v___y_233_);
return v_res_243_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg(lean_object* v_x_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_){
_start:
{
lean_object* v___y_258_; lean_object* v___y_259_; lean_object* v___y_260_; lean_object* v___y_261_; lean_object* v___y_262_; lean_object* v___y_263_; lean_object* v___y_264_; lean_object* v___y_265_; lean_object* v___y_266_; lean_object* v___y_267_; lean_object* v___y_268_; lean_object* v___x_329_; lean_object* v_target_330_; 
v___x_329_ = lean_st_ref_get(v_a_246_);
v_target_330_ = lean_ctor_get(v___x_329_, 2);
lean_inc_ref(v_target_330_);
lean_dec(v___x_329_);
if (lean_obj_tag(v_target_330_) == 2)
{
lean_object* v_goal_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_382_; 
v_goal_331_ = lean_ctor_get(v_target_330_, 0);
v_isSharedCheck_382_ = !lean_is_exclusive(v_target_330_);
if (v_isSharedCheck_382_ == 0)
{
v___x_333_ = v_target_330_;
v_isShared_334_ = v_isSharedCheck_382_;
goto v_resetjp_332_;
}
else
{
lean_inc(v_goal_331_);
lean_dec(v_target_330_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_382_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v_mvarId_335_; lean_object* v___f_336_; lean_object* v___x_337_; 
v_mvarId_335_ = lean_ctor_get(v_goal_331_, 1);
lean_inc(v_mvarId_335_);
v___f_336_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__2___boxed), 11, 1);
lean_closure_set(v___f_336_, 0, v_goal_331_);
v___x_337_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg(v_mvarId_335_, v___f_336_, v_a_247_, v_a_248_, v_a_249_, v_a_250_, v_a_251_, v_a_252_, v_a_253_, v_a_254_, v_a_255_);
if (lean_obj_tag(v___x_337_) == 0)
{
lean_object* v_a_338_; lean_object* v_fst_339_; lean_object* v_snd_340_; lean_object* v___x_342_; 
v_a_338_ = lean_ctor_get(v___x_337_, 0);
lean_inc(v_a_338_);
lean_dec_ref_known(v___x_337_, 1);
v_fst_339_ = lean_ctor_get(v_a_338_, 0);
lean_inc(v_fst_339_);
v_snd_340_ = lean_ctor_get(v_a_338_, 1);
lean_inc(v_snd_340_);
lean_dec(v_a_338_);
if (v_isShared_334_ == 0)
{
lean_ctor_set(v___x_333_, 0, v_snd_340_);
v___x_342_ = v___x_333_;
goto v_reusejp_341_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v_snd_340_);
v___x_342_ = v_reuseFailAlloc_373_;
goto v_reusejp_341_;
}
v_reusejp_341_:
{
lean_object* v___x_343_; lean_object* v_caches_344_; lean_object* v_typeAnalysis_345_; lean_object* v_hypotheses_346_; uint8_t v_didChange_347_; lean_object* v_eprBvProblem_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_371_; 
v___x_343_ = lean_st_ref_take(v_a_246_);
v_caches_344_ = lean_ctor_get(v___x_343_, 0);
v_typeAnalysis_345_ = lean_ctor_get(v___x_343_, 1);
v_hypotheses_346_ = lean_ctor_get(v___x_343_, 3);
v_didChange_347_ = lean_ctor_get_uint8(v___x_343_, sizeof(void*)*5);
v_eprBvProblem_348_ = lean_ctor_get(v___x_343_, 4);
v_isSharedCheck_371_ = !lean_is_exclusive(v___x_343_);
if (v_isSharedCheck_371_ == 0)
{
lean_object* v_unused_372_; 
v_unused_372_ = lean_ctor_get(v___x_343_, 2);
lean_dec(v_unused_372_);
v___x_350_ = v___x_343_;
v_isShared_351_ = v_isSharedCheck_371_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_eprBvProblem_348_);
lean_inc(v_hypotheses_346_);
lean_inc(v_typeAnalysis_345_);
lean_inc(v_caches_344_);
lean_dec(v___x_343_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_371_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
lean_object* v___x_353_; 
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 2, v___x_342_);
v___x_353_ = v___x_350_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_370_; 
v_reuseFailAlloc_370_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_370_, 0, v_caches_344_);
lean_ctor_set(v_reuseFailAlloc_370_, 1, v_typeAnalysis_345_);
lean_ctor_set(v_reuseFailAlloc_370_, 2, v___x_342_);
lean_ctor_set(v_reuseFailAlloc_370_, 3, v_hypotheses_346_);
lean_ctor_set(v_reuseFailAlloc_370_, 4, v_eprBvProblem_348_);
lean_ctor_set_uint8(v_reuseFailAlloc_370_, sizeof(void*)*5, v_didChange_347_);
v___x_353_ = v_reuseFailAlloc_370_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v_typeAnalysis_356_; lean_object* v_target_357_; lean_object* v_hypotheses_358_; uint8_t v_didChange_359_; lean_object* v_eprBvProblem_360_; lean_object* v___x_362_; uint8_t v_isShared_363_; uint8_t v_isSharedCheck_368_; 
v___x_354_ = lean_st_ref_put(v_a_246_, v___x_353_);
v___x_355_ = lean_st_ref_take(v_a_246_);
v_typeAnalysis_356_ = lean_ctor_get(v___x_355_, 1);
v_target_357_ = lean_ctor_get(v___x_355_, 2);
v_hypotheses_358_ = lean_ctor_get(v___x_355_, 3);
v_didChange_359_ = lean_ctor_get_uint8(v___x_355_, sizeof(void*)*5);
v_eprBvProblem_360_ = lean_ctor_get(v___x_355_, 4);
v_isSharedCheck_368_ = !lean_is_exclusive(v___x_355_);
if (v_isSharedCheck_368_ == 0)
{
lean_object* v_unused_369_; 
v_unused_369_ = lean_ctor_get(v___x_355_, 0);
lean_dec(v_unused_369_);
v___x_362_ = v___x_355_;
v_isShared_363_ = v_isSharedCheck_368_;
goto v_resetjp_361_;
}
else
{
lean_inc(v_eprBvProblem_360_);
lean_inc(v_hypotheses_358_);
lean_inc(v_target_357_);
lean_inc(v_typeAnalysis_356_);
lean_dec(v___x_355_);
v___x_362_ = lean_box(0);
v_isShared_363_ = v_isSharedCheck_368_;
goto v_resetjp_361_;
}
v_resetjp_361_:
{
lean_object* v___x_365_; 
if (v_isShared_363_ == 0)
{
lean_ctor_set(v___x_362_, 0, v_fst_339_);
v___x_365_ = v___x_362_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v_fst_339_);
lean_ctor_set(v_reuseFailAlloc_367_, 1, v_typeAnalysis_356_);
lean_ctor_set(v_reuseFailAlloc_367_, 2, v_target_357_);
lean_ctor_set(v_reuseFailAlloc_367_, 3, v_hypotheses_358_);
lean_ctor_set(v_reuseFailAlloc_367_, 4, v_eprBvProblem_360_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, sizeof(void*)*5, v_didChange_359_);
v___x_365_ = v_reuseFailAlloc_367_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
lean_object* v___x_366_; 
v___x_366_ = lean_st_ref_put(v_a_246_, v___x_365_);
v___y_258_ = v_a_245_;
v___y_259_ = v_a_246_;
v___y_260_ = v_a_247_;
v___y_261_ = v_a_248_;
v___y_262_ = v_a_249_;
v___y_263_ = v_a_250_;
v___y_264_ = v_a_251_;
v___y_265_ = v_a_252_;
v___y_266_ = v_a_253_;
v___y_267_ = v_a_254_;
v___y_268_ = v_a_255_;
goto v___jp_257_;
}
}
}
}
}
}
else
{
lean_object* v_a_374_; lean_object* v___x_376_; uint8_t v_isShared_377_; uint8_t v_isSharedCheck_381_; 
lean_del_object(v___x_333_);
lean_dec_ref(v_x_244_);
v_a_374_ = lean_ctor_get(v___x_337_, 0);
v_isSharedCheck_381_ = !lean_is_exclusive(v___x_337_);
if (v_isSharedCheck_381_ == 0)
{
v___x_376_ = v___x_337_;
v_isShared_377_ = v_isSharedCheck_381_;
goto v_resetjp_375_;
}
else
{
lean_inc(v_a_374_);
lean_dec(v___x_337_);
v___x_376_ = lean_box(0);
v_isShared_377_ = v_isSharedCheck_381_;
goto v_resetjp_375_;
}
v_resetjp_375_:
{
lean_object* v___x_379_; 
if (v_isShared_377_ == 0)
{
v___x_379_ = v___x_376_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v_a_374_);
v___x_379_ = v_reuseFailAlloc_380_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
return v___x_379_;
}
}
}
}
}
else
{
lean_dec_ref(v_target_330_);
v___y_258_ = v_a_245_;
v___y_259_ = v_a_246_;
v___y_260_ = v_a_247_;
v___y_261_ = v_a_248_;
v___y_262_ = v_a_249_;
v___y_263_ = v_a_250_;
v___y_264_ = v_a_251_;
v___y_265_ = v_a_252_;
v___y_266_ = v_a_253_;
v___y_267_ = v_a_254_;
v___y_268_ = v_a_255_;
goto v___jp_257_;
}
v___jp_257_:
{
lean_object* v___x_269_; 
lean_inc(v___y_268_);
lean_inc_ref(v___y_267_);
lean_inc(v___y_266_);
lean_inc_ref(v___y_265_);
lean_inc(v___y_264_);
lean_inc_ref(v___y_263_);
lean_inc(v___y_262_);
lean_inc_ref(v___y_261_);
lean_inc(v___y_260_);
lean_inc(v___y_259_);
lean_inc_ref(v___y_258_);
v___x_269_ = lean_apply_12(v_x_244_, v___y_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_, lean_box(0));
if (lean_obj_tag(v___x_269_) == 0)
{
lean_object* v_a_270_; lean_object* v_mode_271_; uint8_t v___x_272_; 
v_a_270_ = lean_ctor_get(v___x_269_, 0);
lean_inc(v_a_270_);
v_mode_271_ = lean_ctor_get(v___y_258_, 1);
v___x_272_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_isPush(v_mode_271_);
if (v___x_272_ == 0)
{
lean_dec(v_a_270_);
return v___x_269_;
}
else
{
lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_327_; 
v_isSharedCheck_327_ = !lean_is_exclusive(v___x_269_);
if (v_isSharedCheck_327_ == 0)
{
lean_object* v_unused_328_; 
v_unused_328_ = lean_ctor_get(v___x_269_, 0);
lean_dec(v_unused_328_);
v___x_274_ = v___x_269_;
v_isShared_275_ = v_isSharedCheck_327_;
goto v_resetjp_273_;
}
else
{
lean_dec(v___x_269_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_327_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___x_276_; lean_object* v_caches_277_; lean_object* v___f_278_; lean_object* v___x_279_; lean_object* v_target_280_; 
v___x_276_ = lean_st_ref_get(v___y_259_);
v_caches_277_ = lean_ctor_get(v___x_276_, 0);
lean_inc_ref(v_caches_277_);
lean_dec(v___x_276_);
v___f_278_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_278_, 0, v_caches_277_);
v___x_279_ = lean_st_ref_get(v___y_259_);
v_target_280_ = lean_ctor_get(v___x_279_, 2);
lean_inc_ref(v_target_280_);
lean_dec(v___x_279_);
if (lean_obj_tag(v_target_280_) == 2)
{
lean_object* v_goal_281_; lean_object* v___x_283_; uint8_t v_isShared_284_; uint8_t v_isSharedCheck_323_; 
lean_del_object(v___x_274_);
v_goal_281_ = lean_ctor_get(v_target_280_, 0);
v_isSharedCheck_323_ = !lean_is_exclusive(v_target_280_);
if (v_isSharedCheck_323_ == 0)
{
v___x_283_ = v_target_280_;
v_isShared_284_ = v_isSharedCheck_323_;
goto v_resetjp_282_;
}
else
{
lean_inc(v_goal_281_);
lean_dec(v_target_280_);
v___x_283_ = lean_box(0);
v_isShared_284_ = v_isSharedCheck_323_;
goto v_resetjp_282_;
}
v_resetjp_282_:
{
lean_object* v_mvarId_285_; lean_object* v___f_286_; lean_object* v___x_287_; 
v_mvarId_285_ = lean_ctor_get(v_goal_281_, 1);
lean_inc(v_mvarId_285_);
v___f_286_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__1___boxed), 12, 2);
lean_closure_set(v___f_286_, 0, v_goal_281_);
lean_closure_set(v___f_286_, 1, v___f_278_);
v___x_287_ = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg(v_mvarId_285_, v___f_286_, v___y_260_, v___y_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_);
if (lean_obj_tag(v___x_287_) == 0)
{
lean_object* v_a_288_; lean_object* v___x_290_; uint8_t v_isShared_291_; uint8_t v_isSharedCheck_314_; 
v_a_288_ = lean_ctor_get(v___x_287_, 0);
v_isSharedCheck_314_ = !lean_is_exclusive(v___x_287_);
if (v_isSharedCheck_314_ == 0)
{
v___x_290_ = v___x_287_;
v_isShared_291_ = v_isSharedCheck_314_;
goto v_resetjp_289_;
}
else
{
lean_inc(v_a_288_);
lean_dec(v___x_287_);
v___x_290_ = lean_box(0);
v_isShared_291_ = v_isSharedCheck_314_;
goto v_resetjp_289_;
}
v_resetjp_289_:
{
lean_object* v_snd_292_; lean_object* v___x_294_; 
v_snd_292_ = lean_ctor_get(v_a_288_, 1);
lean_inc(v_snd_292_);
lean_dec(v_a_288_);
if (v_isShared_284_ == 0)
{
lean_ctor_set(v___x_283_, 0, v_snd_292_);
v___x_294_ = v___x_283_;
goto v_reusejp_293_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v_snd_292_);
v___x_294_ = v_reuseFailAlloc_313_;
goto v_reusejp_293_;
}
v_reusejp_293_:
{
lean_object* v___x_295_; lean_object* v_caches_296_; lean_object* v_typeAnalysis_297_; lean_object* v_hypotheses_298_; uint8_t v_didChange_299_; lean_object* v_eprBvProblem_300_; lean_object* v___x_302_; uint8_t v_isShared_303_; uint8_t v_isSharedCheck_311_; 
v___x_295_ = lean_st_ref_take(v___y_259_);
v_caches_296_ = lean_ctor_get(v___x_295_, 0);
v_typeAnalysis_297_ = lean_ctor_get(v___x_295_, 1);
v_hypotheses_298_ = lean_ctor_get(v___x_295_, 3);
v_didChange_299_ = lean_ctor_get_uint8(v___x_295_, sizeof(void*)*5);
v_eprBvProblem_300_ = lean_ctor_get(v___x_295_, 4);
v_isSharedCheck_311_ = !lean_is_exclusive(v___x_295_);
if (v_isSharedCheck_311_ == 0)
{
lean_object* v_unused_312_; 
v_unused_312_ = lean_ctor_get(v___x_295_, 2);
lean_dec(v_unused_312_);
v___x_302_ = v___x_295_;
v_isShared_303_ = v_isSharedCheck_311_;
goto v_resetjp_301_;
}
else
{
lean_inc(v_eprBvProblem_300_);
lean_inc(v_hypotheses_298_);
lean_inc(v_typeAnalysis_297_);
lean_inc(v_caches_296_);
lean_dec(v___x_295_);
v___x_302_ = lean_box(0);
v_isShared_303_ = v_isSharedCheck_311_;
goto v_resetjp_301_;
}
v_resetjp_301_:
{
lean_object* v___x_305_; 
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 2, v___x_294_);
v___x_305_ = v___x_302_;
goto v_reusejp_304_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v_caches_296_);
lean_ctor_set(v_reuseFailAlloc_310_, 1, v_typeAnalysis_297_);
lean_ctor_set(v_reuseFailAlloc_310_, 2, v___x_294_);
lean_ctor_set(v_reuseFailAlloc_310_, 3, v_hypotheses_298_);
lean_ctor_set(v_reuseFailAlloc_310_, 4, v_eprBvProblem_300_);
lean_ctor_set_uint8(v_reuseFailAlloc_310_, sizeof(void*)*5, v_didChange_299_);
v___x_305_ = v_reuseFailAlloc_310_;
goto v_reusejp_304_;
}
v_reusejp_304_:
{
lean_object* v___x_306_; lean_object* v___x_308_; 
v___x_306_ = lean_st_ref_put(v___y_259_, v___x_305_);
if (v_isShared_291_ == 0)
{
lean_ctor_set(v___x_290_, 0, v_a_270_);
v___x_308_ = v___x_290_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v_a_270_);
v___x_308_ = v_reuseFailAlloc_309_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
return v___x_308_;
}
}
}
}
}
}
else
{
lean_object* v_a_315_; lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_322_; 
lean_del_object(v___x_283_);
lean_dec(v_a_270_);
v_a_315_ = lean_ctor_get(v___x_287_, 0);
v_isSharedCheck_322_ = !lean_is_exclusive(v___x_287_);
if (v_isSharedCheck_322_ == 0)
{
v___x_317_ = v___x_287_;
v_isShared_318_ = v_isSharedCheck_322_;
goto v_resetjp_316_;
}
else
{
lean_inc(v_a_315_);
lean_dec(v___x_287_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_322_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
lean_object* v___x_320_; 
if (v_isShared_318_ == 0)
{
v___x_320_ = v___x_317_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v_a_315_);
v___x_320_ = v_reuseFailAlloc_321_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
return v___x_320_;
}
}
}
}
}
else
{
lean_object* v___x_325_; 
lean_dec_ref(v_target_280_);
lean_dec_ref(v___f_278_);
if (v_isShared_275_ == 0)
{
v___x_325_ = v___x_274_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_326_; 
v_reuseFailAlloc_326_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_326_, 0, v_a_270_);
v___x_325_ = v_reuseFailAlloc_326_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
return v___x_325_;
}
}
}
}
}
else
{
return v___x_269_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___boxed(lean_object* v_x_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_){
_start:
{
lean_object* v_res_396_; 
v_res_396_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg(v_x_383_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_, v_a_391_, v_a_392_, v_a_393_, v_a_394_);
lean_dec(v_a_394_);
lean_dec_ref(v_a_393_);
lean_dec(v_a_392_);
lean_dec_ref(v_a_391_);
lean_dec(v_a_390_);
lean_dec_ref(v_a_389_);
lean_dec(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec(v_a_386_);
lean_dec(v_a_385_);
lean_dec_ref(v_a_384_);
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches(lean_object* v_00_u03b1_397_, lean_object* v_x_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_){
_start:
{
lean_object* v___x_411_; 
v___x_411_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg(v_x_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_);
return v___x_411_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___boxed(lean_object* v_00_u03b1_412_, lean_object* v_x_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_){
_start:
{
lean_object* v_res_426_; 
v_res_426_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches(v_00_u03b1_412_, v_x_413_, v_a_414_, v_a_415_, v_a_416_, v_a_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_, v_a_424_);
lean_dec(v_a_424_);
lean_dec_ref(v_a_423_);
lean_dec(v_a_422_);
lean_dec_ref(v_a_421_);
lean_dec(v_a_420_);
lean_dec_ref(v_a_419_);
lean_dec(v_a_418_);
lean_dec_ref(v_a_417_);
lean_dec(v_a_416_);
lean_dec(v_a_415_);
lean_dec_ref(v_a_414_);
return v_res_426_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__0(void){
_start:
{
lean_object* v___x_427_; 
v___x_427_ = l_instMonadEIO___redArg();
return v___x_427_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0(lean_object* v_msg_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_){
_start:
{
lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v_toApplicative_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_515_; 
v___x_445_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__0);
v___x_446_ = l_StateRefT_x27_instMonad___redArg(v___x_445_);
v_toApplicative_447_ = lean_ctor_get(v___x_446_, 0);
v_isSharedCheck_515_ = !lean_is_exclusive(v___x_446_);
if (v_isSharedCheck_515_ == 0)
{
lean_object* v_unused_516_; 
v_unused_516_ = lean_ctor_get(v___x_446_, 1);
lean_dec(v_unused_516_);
v___x_449_ = v___x_446_;
v_isShared_450_ = v_isSharedCheck_515_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_toApplicative_447_);
lean_dec(v___x_446_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_515_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
lean_object* v_toFunctor_451_; lean_object* v_toSeq_452_; lean_object* v_toSeqLeft_453_; lean_object* v_toSeqRight_454_; lean_object* v___x_456_; uint8_t v_isShared_457_; uint8_t v_isSharedCheck_513_; 
v_toFunctor_451_ = lean_ctor_get(v_toApplicative_447_, 0);
v_toSeq_452_ = lean_ctor_get(v_toApplicative_447_, 2);
v_toSeqLeft_453_ = lean_ctor_get(v_toApplicative_447_, 3);
v_toSeqRight_454_ = lean_ctor_get(v_toApplicative_447_, 4);
v_isSharedCheck_513_ = !lean_is_exclusive(v_toApplicative_447_);
if (v_isSharedCheck_513_ == 0)
{
lean_object* v_unused_514_; 
v_unused_514_ = lean_ctor_get(v_toApplicative_447_, 1);
lean_dec(v_unused_514_);
v___x_456_ = v_toApplicative_447_;
v_isShared_457_ = v_isSharedCheck_513_;
goto v_resetjp_455_;
}
else
{
lean_inc(v_toSeqRight_454_);
lean_inc(v_toSeqLeft_453_);
lean_inc(v_toSeq_452_);
lean_inc(v_toFunctor_451_);
lean_dec(v_toApplicative_447_);
v___x_456_ = lean_box(0);
v_isShared_457_ = v_isSharedCheck_513_;
goto v_resetjp_455_;
}
v_resetjp_455_:
{
lean_object* v___f_458_; lean_object* v___f_459_; lean_object* v___f_460_; lean_object* v___f_461_; lean_object* v___x_462_; lean_object* v___f_463_; lean_object* v___f_464_; lean_object* v___f_465_; lean_object* v___x_467_; 
v___f_458_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__1));
v___f_459_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__2));
lean_inc_ref(v_toFunctor_451_);
v___f_460_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_460_, 0, v_toFunctor_451_);
v___f_461_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_461_, 0, v_toFunctor_451_);
v___x_462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_462_, 0, v___f_460_);
lean_ctor_set(v___x_462_, 1, v___f_461_);
v___f_463_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_463_, 0, v_toSeqRight_454_);
v___f_464_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_464_, 0, v_toSeqLeft_453_);
v___f_465_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_465_, 0, v_toSeq_452_);
if (v_isShared_457_ == 0)
{
lean_ctor_set(v___x_456_, 4, v___f_463_);
lean_ctor_set(v___x_456_, 3, v___f_464_);
lean_ctor_set(v___x_456_, 2, v___f_465_);
lean_ctor_set(v___x_456_, 1, v___f_458_);
lean_ctor_set(v___x_456_, 0, v___x_462_);
v___x_467_ = v___x_456_;
goto v_reusejp_466_;
}
else
{
lean_object* v_reuseFailAlloc_512_; 
v_reuseFailAlloc_512_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_512_, 0, v___x_462_);
lean_ctor_set(v_reuseFailAlloc_512_, 1, v___f_458_);
lean_ctor_set(v_reuseFailAlloc_512_, 2, v___f_465_);
lean_ctor_set(v_reuseFailAlloc_512_, 3, v___f_464_);
lean_ctor_set(v_reuseFailAlloc_512_, 4, v___f_463_);
v___x_467_ = v_reuseFailAlloc_512_;
goto v_reusejp_466_;
}
v_reusejp_466_:
{
lean_object* v___x_469_; 
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 1, v___f_459_);
lean_ctor_set(v___x_449_, 0, v___x_467_);
v___x_469_ = v___x_449_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v___x_467_);
lean_ctor_set(v_reuseFailAlloc_511_, 1, v___f_459_);
v___x_469_ = v_reuseFailAlloc_511_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
lean_object* v___x_470_; lean_object* v_toApplicative_471_; lean_object* v___x_473_; uint8_t v_isShared_474_; uint8_t v_isSharedCheck_509_; 
v___x_470_ = l_StateRefT_x27_instMonad___redArg(v___x_469_);
v_toApplicative_471_ = lean_ctor_get(v___x_470_, 0);
v_isSharedCheck_509_ = !lean_is_exclusive(v___x_470_);
if (v_isSharedCheck_509_ == 0)
{
lean_object* v_unused_510_; 
v_unused_510_ = lean_ctor_get(v___x_470_, 1);
lean_dec(v_unused_510_);
v___x_473_ = v___x_470_;
v_isShared_474_ = v_isSharedCheck_509_;
goto v_resetjp_472_;
}
else
{
lean_inc(v_toApplicative_471_);
lean_dec(v___x_470_);
v___x_473_ = lean_box(0);
v_isShared_474_ = v_isSharedCheck_509_;
goto v_resetjp_472_;
}
v_resetjp_472_:
{
lean_object* v_toFunctor_475_; lean_object* v_toSeq_476_; lean_object* v_toSeqLeft_477_; lean_object* v_toSeqRight_478_; lean_object* v___x_480_; uint8_t v_isShared_481_; uint8_t v_isSharedCheck_507_; 
v_toFunctor_475_ = lean_ctor_get(v_toApplicative_471_, 0);
v_toSeq_476_ = lean_ctor_get(v_toApplicative_471_, 2);
v_toSeqLeft_477_ = lean_ctor_get(v_toApplicative_471_, 3);
v_toSeqRight_478_ = lean_ctor_get(v_toApplicative_471_, 4);
v_isSharedCheck_507_ = !lean_is_exclusive(v_toApplicative_471_);
if (v_isSharedCheck_507_ == 0)
{
lean_object* v_unused_508_; 
v_unused_508_ = lean_ctor_get(v_toApplicative_471_, 1);
lean_dec(v_unused_508_);
v___x_480_ = v_toApplicative_471_;
v_isShared_481_ = v_isSharedCheck_507_;
goto v_resetjp_479_;
}
else
{
lean_inc(v_toSeqRight_478_);
lean_inc(v_toSeqLeft_477_);
lean_inc(v_toSeq_476_);
lean_inc(v_toFunctor_475_);
lean_dec(v_toApplicative_471_);
v___x_480_ = lean_box(0);
v_isShared_481_ = v_isSharedCheck_507_;
goto v_resetjp_479_;
}
v_resetjp_479_:
{
lean_object* v___f_482_; lean_object* v___f_483_; lean_object* v___f_484_; lean_object* v___f_485_; lean_object* v___x_486_; lean_object* v___f_487_; lean_object* v___f_488_; lean_object* v___f_489_; lean_object* v___x_491_; 
v___f_482_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__3));
v___f_483_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__4));
lean_inc_ref(v_toFunctor_475_);
v___f_484_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_484_, 0, v_toFunctor_475_);
v___f_485_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_485_, 0, v_toFunctor_475_);
v___x_486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_486_, 0, v___f_484_);
lean_ctor_set(v___x_486_, 1, v___f_485_);
v___f_487_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_487_, 0, v_toSeqRight_478_);
v___f_488_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_488_, 0, v_toSeqLeft_477_);
v___f_489_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_489_, 0, v_toSeq_476_);
if (v_isShared_481_ == 0)
{
lean_ctor_set(v___x_480_, 4, v___f_487_);
lean_ctor_set(v___x_480_, 3, v___f_488_);
lean_ctor_set(v___x_480_, 2, v___f_489_);
lean_ctor_set(v___x_480_, 1, v___f_482_);
lean_ctor_set(v___x_480_, 0, v___x_486_);
v___x_491_ = v___x_480_;
goto v_reusejp_490_;
}
else
{
lean_object* v_reuseFailAlloc_506_; 
v_reuseFailAlloc_506_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_506_, 0, v___x_486_);
lean_ctor_set(v_reuseFailAlloc_506_, 1, v___f_482_);
lean_ctor_set(v_reuseFailAlloc_506_, 2, v___f_489_);
lean_ctor_set(v_reuseFailAlloc_506_, 3, v___f_488_);
lean_ctor_set(v_reuseFailAlloc_506_, 4, v___f_487_);
v___x_491_ = v_reuseFailAlloc_506_;
goto v_reusejp_490_;
}
v_reusejp_490_:
{
lean_object* v___x_493_; 
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 1, v___f_483_);
lean_ctor_set(v___x_473_, 0, v___x_491_);
v___x_493_ = v___x_473_;
goto v_reusejp_492_;
}
else
{
lean_object* v_reuseFailAlloc_505_; 
v_reuseFailAlloc_505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_505_, 0, v___x_491_);
lean_ctor_set(v_reuseFailAlloc_505_, 1, v___f_483_);
v___x_493_ = v_reuseFailAlloc_505_;
goto v_reusejp_492_;
}
v_reusejp_492_:
{
lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___f_502_; lean_object* v___x_17671__overap_503_; lean_object* v___x_504_; 
v___x_494_ = l_StateRefT_x27_instMonad___redArg(v___x_493_);
v___x_495_ = l_ReaderT_instMonad___redArg(v___x_494_);
v___x_496_ = l_StateRefT_x27_instMonad___redArg(v___x_495_);
v___x_497_ = l_ReaderT_instMonad___redArg(v___x_496_);
v___x_498_ = l_ReaderT_instMonad___redArg(v___x_497_);
v___x_499_ = l_StateRefT_x27_instMonad___redArg(v___x_498_);
v___x_500_ = lean_box(0);
v___x_501_ = l_instInhabitedOfMonad___redArg(v___x_499_, v___x_500_);
v___f_502_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_502_, 0, v___x_501_);
v___x_17671__overap_503_ = lean_panic_fn_borrowed(v___f_502_, v_msg_432_);
lean_dec_ref(v___f_502_);
lean_inc(v___y_443_);
lean_inc_ref(v___y_442_);
lean_inc(v___y_441_);
lean_inc_ref(v___y_440_);
lean_inc(v___y_439_);
lean_inc_ref(v___y_438_);
lean_inc(v___y_437_);
lean_inc_ref(v___y_436_);
lean_inc(v___y_435_);
lean_inc(v___y_434_);
lean_inc_ref(v___y_433_);
v___x_504_ = lean_apply_12(v___x_17671__overap_503_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_, v___y_438_, v___y_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_, lean_box(0));
return v___x_504_;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___boxed(lean_object* v_msg_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_){
_start:
{
lean_object* v_res_530_; 
v_res_530_ = l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0(v_msg_517_, v___y_518_, v___y_519_, v___y_520_, v___y_521_, v___y_522_, v___y_523_, v___y_524_, v___y_525_, v___y_526_, v___y_527_, v___y_528_);
lean_dec(v___y_528_);
lean_dec_ref(v___y_527_);
lean_dec(v___y_526_);
lean_dec_ref(v___y_525_);
lean_dec(v___y_524_);
lean_dec_ref(v___y_523_);
lean_dec(v___y_522_);
lean_dec_ref(v___y_521_);
lean_dec(v___y_520_);
lean_dec(v___y_519_);
lean_dec_ref(v___y_518_);
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg___lam__0(lean_object* v_k_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v_b_539_, lean_object* v_c_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_){
_start:
{
lean_object* v___x_546_; 
lean_inc(v___y_544_);
lean_inc_ref(v___y_543_);
lean_inc(v___y_542_);
lean_inc_ref(v___y_541_);
lean_inc(v___y_538_);
lean_inc_ref(v___y_537_);
lean_inc(v___y_536_);
lean_inc_ref(v___y_535_);
lean_inc(v___y_534_);
lean_inc(v___y_533_);
lean_inc_ref(v___y_532_);
v___x_546_ = lean_apply_14(v_k_531_, v_b_539_, v_c_540_, v___y_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_, v___y_538_, v___y_541_, v___y_542_, v___y_543_, v___y_544_, lean_box(0));
return v___x_546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg___lam__0___boxed(lean_object* v_k_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v_b_555_, lean_object* v_c_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_){
_start:
{
lean_object* v_res_562_; 
v_res_562_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg___lam__0(v_k_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v_b_555_, v_c_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_);
lean_dec(v___y_560_);
lean_dec_ref(v___y_559_);
lean_dec(v___y_558_);
lean_dec_ref(v___y_557_);
lean_dec(v___y_554_);
lean_dec_ref(v___y_553_);
lean_dec(v___y_552_);
lean_dec_ref(v___y_551_);
lean_dec(v___y_550_);
lean_dec(v___y_549_);
lean_dec_ref(v___y_548_);
return v_res_562_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg(lean_object* v_type_563_, lean_object* v_maxFVars_x3f_564_, lean_object* v_k_565_, uint8_t v_cleanupAnnotations_566_, uint8_t v_whnfType_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_){
_start:
{
lean_object* v___f_580_; lean_object* v___x_581_; 
lean_inc(v___y_574_);
lean_inc_ref(v___y_573_);
lean_inc(v___y_572_);
lean_inc_ref(v___y_571_);
lean_inc(v___y_570_);
lean_inc(v___y_569_);
lean_inc_ref(v___y_568_);
v___f_580_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg___lam__0___boxed), 15, 8);
lean_closure_set(v___f_580_, 0, v_k_565_);
lean_closure_set(v___f_580_, 1, v___y_568_);
lean_closure_set(v___f_580_, 2, v___y_569_);
lean_closure_set(v___f_580_, 3, v___y_570_);
lean_closure_set(v___f_580_, 4, v___y_571_);
lean_closure_set(v___f_580_, 5, v___y_572_);
lean_closure_set(v___f_580_, 6, v___y_573_);
lean_closure_set(v___f_580_, 7, v___y_574_);
v___x_581_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_563_, v_maxFVars_x3f_564_, v___f_580_, v_cleanupAnnotations_566_, v_whnfType_567_, v___y_575_, v___y_576_, v___y_577_, v___y_578_);
if (lean_obj_tag(v___x_581_) == 0)
{
return v___x_581_;
}
else
{
lean_object* v_a_582_; lean_object* v___x_584_; uint8_t v_isShared_585_; uint8_t v_isSharedCheck_589_; 
v_a_582_ = lean_ctor_get(v___x_581_, 0);
v_isSharedCheck_589_ = !lean_is_exclusive(v___x_581_);
if (v_isSharedCheck_589_ == 0)
{
v___x_584_ = v___x_581_;
v_isShared_585_ = v_isSharedCheck_589_;
goto v_resetjp_583_;
}
else
{
lean_inc(v_a_582_);
lean_dec(v___x_581_);
v___x_584_ = lean_box(0);
v_isShared_585_ = v_isSharedCheck_589_;
goto v_resetjp_583_;
}
v_resetjp_583_:
{
lean_object* v___x_587_; 
if (v_isShared_585_ == 0)
{
v___x_587_ = v___x_584_;
goto v_reusejp_586_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v_a_582_);
v___x_587_ = v_reuseFailAlloc_588_;
goto v_reusejp_586_;
}
v_reusejp_586_:
{
return v___x_587_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg___boxed(lean_object** _args){
lean_object* v_type_590_ = _args[0];
lean_object* v_maxFVars_x3f_591_ = _args[1];
lean_object* v_k_592_ = _args[2];
lean_object* v_cleanupAnnotations_593_ = _args[3];
lean_object* v_whnfType_594_ = _args[4];
lean_object* v___y_595_ = _args[5];
lean_object* v___y_596_ = _args[6];
lean_object* v___y_597_ = _args[7];
lean_object* v___y_598_ = _args[8];
lean_object* v___y_599_ = _args[9];
lean_object* v___y_600_ = _args[10];
lean_object* v___y_601_ = _args[11];
lean_object* v___y_602_ = _args[12];
lean_object* v___y_603_ = _args[13];
lean_object* v___y_604_ = _args[14];
lean_object* v___y_605_ = _args[15];
lean_object* v___y_606_ = _args[16];
_start:
{
uint8_t v_cleanupAnnotations_boxed_607_; uint8_t v_whnfType_boxed_608_; lean_object* v_res_609_; 
v_cleanupAnnotations_boxed_607_ = lean_unbox(v_cleanupAnnotations_593_);
v_whnfType_boxed_608_ = lean_unbox(v_whnfType_594_);
v_res_609_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg(v_type_590_, v_maxFVars_x3f_591_, v_k_592_, v_cleanupAnnotations_boxed_607_, v_whnfType_boxed_608_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_);
lean_dec(v___y_605_);
lean_dec_ref(v___y_604_);
lean_dec(v___y_603_);
lean_dec_ref(v___y_602_);
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
lean_dec(v___y_599_);
lean_dec_ref(v___y_598_);
lean_dec(v___y_597_);
lean_dec(v___y_596_);
lean_dec_ref(v___y_595_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2(lean_object* v_00_u03b1_610_, lean_object* v_type_611_, lean_object* v_maxFVars_x3f_612_, lean_object* v_k_613_, uint8_t v_cleanupAnnotations_614_, uint8_t v_whnfType_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_, lean_object* v___y_626_){
_start:
{
lean_object* v___x_628_; 
v___x_628_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg(v_type_611_, v_maxFVars_x3f_612_, v_k_613_, v_cleanupAnnotations_614_, v_whnfType_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_, v___y_626_);
return v___x_628_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___boxed(lean_object** _args){
lean_object* v_00_u03b1_629_ = _args[0];
lean_object* v_type_630_ = _args[1];
lean_object* v_maxFVars_x3f_631_ = _args[2];
lean_object* v_k_632_ = _args[3];
lean_object* v_cleanupAnnotations_633_ = _args[4];
lean_object* v_whnfType_634_ = _args[5];
lean_object* v___y_635_ = _args[6];
lean_object* v___y_636_ = _args[7];
lean_object* v___y_637_ = _args[8];
lean_object* v___y_638_ = _args[9];
lean_object* v___y_639_ = _args[10];
lean_object* v___y_640_ = _args[11];
lean_object* v___y_641_ = _args[12];
lean_object* v___y_642_ = _args[13];
lean_object* v___y_643_ = _args[14];
lean_object* v___y_644_ = _args[15];
lean_object* v___y_645_ = _args[16];
lean_object* v___y_646_ = _args[17];
_start:
{
uint8_t v_cleanupAnnotations_boxed_647_; uint8_t v_whnfType_boxed_648_; lean_object* v_res_649_; 
v_cleanupAnnotations_boxed_647_ = lean_unbox(v_cleanupAnnotations_633_);
v_whnfType_boxed_648_ = lean_unbox(v_whnfType_634_);
v_res_649_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2(v_00_u03b1_629_, v_type_630_, v_maxFVars_x3f_631_, v_k_632_, v_cleanupAnnotations_boxed_647_, v_whnfType_boxed_648_, v___y_635_, v___y_636_, v___y_637_, v___y_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_, v___y_643_, v___y_644_, v___y_645_);
lean_dec(v___y_645_);
lean_dec_ref(v___y_644_);
lean_dec(v___y_643_);
lean_dec_ref(v___y_642_);
lean_dec(v___y_641_);
lean_dec_ref(v___y_640_);
lean_dec(v___y_639_);
lean_dec_ref(v___y_638_);
lean_dec(v___y_637_);
lean_dec(v___y_636_);
lean_dec_ref(v___y_635_);
return v_res_649_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1_spec__1(lean_object* v_msgData_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_){
_start:
{
lean_object* v___x_656_; lean_object* v_env_657_; uint8_t v___x_658_; lean_object* v_env_659_; lean_object* v___x_660_; lean_object* v_toCold_661_; lean_object* v_mctx_662_; lean_object* v_lctx_663_; lean_object* v_options_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; 
v___x_656_ = lean_st_ref_get(v___y_654_);
v_env_657_ = lean_ctor_get(v___x_656_, 0);
lean_inc_ref(v_env_657_);
lean_dec(v___x_656_);
v___x_658_ = 0;
v_env_659_ = l_Lean_Environment_setRecordingDeps(v_env_657_, v___x_658_);
v___x_660_ = lean_st_ref_get(v___y_652_);
v_toCold_661_ = lean_ctor_get(v___y_653_, 0);
v_mctx_662_ = lean_ctor_get(v___x_660_, 0);
lean_inc_ref(v_mctx_662_);
lean_dec(v___x_660_);
v_lctx_663_ = lean_ctor_get(v___y_651_, 2);
v_options_664_ = lean_ctor_get(v_toCold_661_, 2);
lean_inc_ref(v_options_664_);
lean_inc_ref(v_lctx_663_);
v___x_665_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_665_, 0, v_env_659_);
lean_ctor_set(v___x_665_, 1, v_mctx_662_);
lean_ctor_set(v___x_665_, 2, v_lctx_663_);
lean_ctor_set(v___x_665_, 3, v_options_664_);
v___x_666_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_666_, 0, v___x_665_);
lean_ctor_set(v___x_666_, 1, v_msgData_650_);
v___x_667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_667_, 0, v___x_666_);
return v___x_667_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1_spec__1___boxed(lean_object* v_msgData_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_){
_start:
{
lean_object* v_res_674_; 
v_res_674_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1_spec__1(v_msgData_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_);
lean_dec(v___y_672_);
lean_dec_ref(v___y_671_);
lean_dec(v___y_670_);
lean_dec_ref(v___y_669_);
return v_res_674_;
}
}
static double _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_675_; double v___x_676_; 
v___x_675_ = lean_unsigned_to_nat(0u);
v___x_676_ = lean_float_of_nat(v___x_675_);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(lean_object* v_cls_680_, lean_object* v_msg_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_){
_start:
{
lean_object* v_ref_687_; lean_object* v___x_688_; lean_object* v_a_689_; lean_object* v___x_691_; uint8_t v_isShared_692_; uint8_t v_isSharedCheck_734_; 
v_ref_687_ = lean_ctor_get(v___y_684_, 2);
v___x_688_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1_spec__1(v_msg_681_, v___y_682_, v___y_683_, v___y_684_, v___y_685_);
v_a_689_ = lean_ctor_get(v___x_688_, 0);
v_isSharedCheck_734_ = !lean_is_exclusive(v___x_688_);
if (v_isSharedCheck_734_ == 0)
{
v___x_691_ = v___x_688_;
v_isShared_692_ = v_isSharedCheck_734_;
goto v_resetjp_690_;
}
else
{
lean_inc(v_a_689_);
lean_dec(v___x_688_);
v___x_691_ = lean_box(0);
v_isShared_692_ = v_isSharedCheck_734_;
goto v_resetjp_690_;
}
v_resetjp_690_:
{
lean_object* v___x_693_; lean_object* v_traceState_694_; lean_object* v_env_695_; lean_object* v_nextMacroScope_696_; lean_object* v_ngen_697_; lean_object* v_auxDeclNGen_698_; lean_object* v_cache_699_; lean_object* v_recordedDeps_700_; lean_object* v_messages_701_; lean_object* v_infoState_702_; lean_object* v_snapshotTasks_703_; lean_object* v___x_705_; uint8_t v_isShared_706_; uint8_t v_isSharedCheck_733_; 
v___x_693_ = lean_st_ref_take(v___y_685_);
v_traceState_694_ = lean_ctor_get(v___x_693_, 4);
v_env_695_ = lean_ctor_get(v___x_693_, 0);
v_nextMacroScope_696_ = lean_ctor_get(v___x_693_, 1);
v_ngen_697_ = lean_ctor_get(v___x_693_, 2);
v_auxDeclNGen_698_ = lean_ctor_get(v___x_693_, 3);
v_cache_699_ = lean_ctor_get(v___x_693_, 5);
v_recordedDeps_700_ = lean_ctor_get(v___x_693_, 6);
v_messages_701_ = lean_ctor_get(v___x_693_, 7);
v_infoState_702_ = lean_ctor_get(v___x_693_, 8);
v_snapshotTasks_703_ = lean_ctor_get(v___x_693_, 9);
v_isSharedCheck_733_ = !lean_is_exclusive(v___x_693_);
if (v_isSharedCheck_733_ == 0)
{
v___x_705_ = v___x_693_;
v_isShared_706_ = v_isSharedCheck_733_;
goto v_resetjp_704_;
}
else
{
lean_inc(v_snapshotTasks_703_);
lean_inc(v_infoState_702_);
lean_inc(v_messages_701_);
lean_inc(v_recordedDeps_700_);
lean_inc(v_cache_699_);
lean_inc(v_traceState_694_);
lean_inc(v_auxDeclNGen_698_);
lean_inc(v_ngen_697_);
lean_inc(v_nextMacroScope_696_);
lean_inc(v_env_695_);
lean_dec(v___x_693_);
v___x_705_ = lean_box(0);
v_isShared_706_ = v_isSharedCheck_733_;
goto v_resetjp_704_;
}
v_resetjp_704_:
{
uint64_t v_tid_707_; lean_object* v_traces_708_; lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_732_; 
v_tid_707_ = lean_ctor_get_uint64(v_traceState_694_, sizeof(void*)*1);
v_traces_708_ = lean_ctor_get(v_traceState_694_, 0);
v_isSharedCheck_732_ = !lean_is_exclusive(v_traceState_694_);
if (v_isSharedCheck_732_ == 0)
{
v___x_710_ = v_traceState_694_;
v_isShared_711_ = v_isSharedCheck_732_;
goto v_resetjp_709_;
}
else
{
lean_inc(v_traces_708_);
lean_dec(v_traceState_694_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_732_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
lean_object* v___x_712_; lean_object* v___x_713_; double v___x_714_; uint8_t v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_723_; 
v___x_712_ = lean_box(0);
v___x_713_ = lean_box(0);
v___x_714_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0);
v___x_715_ = 0;
v___x_716_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_717_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_717_, 0, v_cls_680_);
lean_ctor_set(v___x_717_, 1, v___x_713_);
lean_ctor_set(v___x_717_, 2, v___x_716_);
lean_ctor_set_float(v___x_717_, sizeof(void*)*3, v___x_714_);
lean_ctor_set_float(v___x_717_, sizeof(void*)*3 + 8, v___x_714_);
lean_ctor_set_uint8(v___x_717_, sizeof(void*)*3 + 16, v___x_715_);
v___x_718_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__2));
v___x_719_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_719_, 0, v___x_717_);
lean_ctor_set(v___x_719_, 1, v_a_689_);
lean_ctor_set(v___x_719_, 2, v___x_718_);
lean_inc(v_ref_687_);
v___x_720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_720_, 0, v_ref_687_);
lean_ctor_set(v___x_720_, 1, v___x_719_);
v___x_721_ = l_Lean_PersistentArray_push___redArg(v_traces_708_, v___x_720_);
if (v_isShared_711_ == 0)
{
lean_ctor_set(v___x_710_, 0, v___x_721_);
v___x_723_ = v___x_710_;
goto v_reusejp_722_;
}
else
{
lean_object* v_reuseFailAlloc_731_; 
v_reuseFailAlloc_731_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_731_, 0, v___x_721_);
lean_ctor_set_uint64(v_reuseFailAlloc_731_, sizeof(void*)*1, v_tid_707_);
v___x_723_ = v_reuseFailAlloc_731_;
goto v_reusejp_722_;
}
v_reusejp_722_:
{
lean_object* v___x_725_; 
if (v_isShared_706_ == 0)
{
lean_ctor_set(v___x_705_, 4, v___x_723_);
v___x_725_ = v___x_705_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v_env_695_);
lean_ctor_set(v_reuseFailAlloc_730_, 1, v_nextMacroScope_696_);
lean_ctor_set(v_reuseFailAlloc_730_, 2, v_ngen_697_);
lean_ctor_set(v_reuseFailAlloc_730_, 3, v_auxDeclNGen_698_);
lean_ctor_set(v_reuseFailAlloc_730_, 4, v___x_723_);
lean_ctor_set(v_reuseFailAlloc_730_, 5, v_cache_699_);
lean_ctor_set(v_reuseFailAlloc_730_, 6, v_recordedDeps_700_);
lean_ctor_set(v_reuseFailAlloc_730_, 7, v_messages_701_);
lean_ctor_set(v_reuseFailAlloc_730_, 8, v_infoState_702_);
lean_ctor_set(v_reuseFailAlloc_730_, 9, v_snapshotTasks_703_);
v___x_725_ = v_reuseFailAlloc_730_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
lean_object* v___x_726_; lean_object* v___x_728_; 
v___x_726_ = lean_st_ref_put(v___y_685_, v___x_725_);
if (v_isShared_692_ == 0)
{
lean_ctor_set(v___x_691_, 0, v___x_712_);
v___x_728_ = v___x_691_;
goto v_reusejp_727_;
}
else
{
lean_object* v_reuseFailAlloc_729_; 
v_reuseFailAlloc_729_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_729_, 0, v___x_712_);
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
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___boxed(lean_object* v_cls_735_, lean_object* v_msg_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_){
_start:
{
lean_object* v_res_742_; 
v_res_742_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(v_cls_735_, v_msg_736_, v___y_737_, v___y_738_, v___y_739_, v___y_740_);
lean_dec(v___y_740_);
lean_dec_ref(v___y_739_);
lean_dec(v___y_738_);
lean_dec_ref(v___y_737_);
return v_res_742_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__3(void){
_start:
{
lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; 
v___x_746_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__2));
v___x_747_ = lean_unsigned_to_nat(6u);
v___x_748_ = lean_unsigned_to_nat(103u);
v___x_749_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__1));
v___x_750_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__0));
v___x_751_ = l_mkPanicMessageWithDecl(v___x_750_, v___x_749_, v___x_748_, v___x_747_, v___x_746_);
return v___x_751_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11(void){
_start:
{
lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; 
v___x_764_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8));
v___x_765_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__10));
v___x_766_ = l_Lean_Name_append(v___x_765_, v___x_764_);
return v___x_766_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__13(void){
_start:
{
lean_object* v___x_768_; lean_object* v___x_769_; 
v___x_768_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__12));
v___x_769_ = l_Lean_stringToMessageData(v___x_768_);
return v___x_769_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__17(void){
_start:
{
lean_object* v___x_775_; lean_object* v___x_776_; 
v___x_775_ = lean_unsigned_to_nat(0u);
v___x_776_ = l_Lean_Level_ofNat(v___x_775_);
return v___x_776_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__18(void){
_start:
{
lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_777_ = lean_box(0);
v___x_778_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__17, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__17_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__17);
v___x_779_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_779_, 0, v___x_778_);
lean_ctor_set(v___x_779_, 1, v___x_777_);
return v___x_779_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__19(void){
_start:
{
lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; 
v___x_780_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__18, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__18_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__18);
v___x_781_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__16));
v___x_782_ = l_Lean_mkConst(v___x_781_, v___x_780_);
return v___x_782_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0(lean_object* v___x_783_, lean_object* v_rewrite_784_, lean_object* v_name_785_, lean_object* v_source_786_, lean_object* v_boundSorts_787_, lean_object* v_value_788_, lean_object* v_xs_789_, lean_object* v_body_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_){
_start:
{
lean_object* v___x_803_; uint8_t v___x_804_; 
v___x_803_ = lean_array_get_size(v_xs_789_);
v___x_804_ = lean_nat_dec_eq(v___x_803_, v___x_783_);
if (v___x_804_ == 0)
{
lean_object* v___x_805_; lean_object* v___x_806_; 
lean_dec_ref(v_body_790_);
lean_dec_ref(v_xs_789_);
lean_dec_ref(v_value_788_);
lean_dec_ref(v_boundSorts_787_);
lean_dec(v_source_786_);
lean_dec(v_name_785_);
lean_dec_ref(v_rewrite_784_);
v___x_805_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__3, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__3);
v___x_806_ = l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0(v___x_805_, v___y_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_);
return v___x_806_;
}
else
{
lean_object* v___x_807_; 
v___x_807_ = l_Lean_Meta_Sym_shareCommon(v_body_790_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_);
if (lean_obj_tag(v___x_807_) == 0)
{
lean_object* v_a_808_; lean_object* v___x_809_; 
v_a_808_ = lean_ctor_get(v___x_807_, 0);
lean_inc(v_a_808_);
lean_dec_ref_known(v___x_807_, 1);
lean_inc(v___y_801_);
lean_inc_ref(v___y_800_);
lean_inc(v___y_799_);
lean_inc_ref(v___y_798_);
lean_inc(v___y_797_);
lean_inc_ref(v___y_796_);
lean_inc(v___y_795_);
lean_inc_ref(v___y_794_);
lean_inc(v___y_793_);
lean_inc(v___y_792_);
lean_inc_ref(v___y_791_);
v___x_809_ = lean_apply_13(v_rewrite_784_, v_a_808_, v___y_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_, lean_box(0));
if (lean_obj_tag(v___x_809_) == 0)
{
lean_object* v_a_810_; lean_object* v___x_812_; uint8_t v_isShared_813_; uint8_t v_isSharedCheck_881_; 
v_a_810_ = lean_ctor_get(v___x_809_, 0);
v_isSharedCheck_881_ = !lean_is_exclusive(v___x_809_);
if (v_isSharedCheck_881_ == 0)
{
v___x_812_ = v___x_809_;
v_isShared_813_ = v_isSharedCheck_881_;
goto v_resetjp_811_;
}
else
{
lean_inc(v_a_810_);
lean_dec(v___x_809_);
v___x_812_ = lean_box(0);
v_isShared_813_ = v_isSharedCheck_881_;
goto v_resetjp_811_;
}
v_resetjp_811_:
{
lean_object* v_type_814_; lean_object* v_type_x27_815_; lean_object* v_proof_x3f_816_; uint8_t v___x_817_; 
v_type_814_ = lean_ctor_get(v_a_810_, 0);
lean_inc_ref(v_type_814_);
v_type_x27_815_ = lean_ctor_get(v_a_810_, 1);
lean_inc_ref(v_type_x27_815_);
v_proof_x3f_816_ = lean_ctor_get(v_a_810_, 2);
lean_inc(v_proof_x3f_816_);
lean_dec(v_a_810_);
v___x_817_ = l_Lean_Expr_isTrue(v_type_x27_815_);
if (v___x_817_ == 0)
{
lean_object* v___x_818_; 
lean_del_object(v___x_812_);
lean_inc_ref(v_type_x27_815_);
lean_inc_ref(v_xs_789_);
v___x_818_ = l_Lean_Meta_Sym_mkForallFVarsS(v_xs_789_, v_type_x27_815_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_);
if (lean_obj_tag(v___x_818_) == 0)
{
lean_object* v_a_819_; lean_object* v___x_821_; uint8_t v_isShared_822_; uint8_t v_isSharedCheck_868_; 
v_a_819_ = lean_ctor_get(v___x_818_, 0);
v_isSharedCheck_868_ = !lean_is_exclusive(v___x_818_);
if (v_isSharedCheck_868_ == 0)
{
v___x_821_ = v___x_818_;
v_isShared_822_ = v_isSharedCheck_868_;
goto v_resetjp_820_;
}
else
{
lean_inc(v_a_819_);
lean_dec(v___x_818_);
v___x_821_ = lean_box(0);
v_isShared_822_ = v_isSharedCheck_868_;
goto v_resetjp_820_;
}
v_resetjp_820_:
{
lean_object* v___y_824_; lean_object* v___y_832_; lean_object* v___x_864_; 
v___x_864_ = l_Lean_mkAppN(v_value_788_, v_xs_789_);
if (lean_obj_tag(v_proof_x3f_816_) == 0)
{
lean_dec_ref(v_type_x27_815_);
lean_dec_ref(v_type_814_);
v___y_832_ = v___x_864_;
goto v___jp_831_;
}
else
{
lean_object* v_val_865_; lean_object* v___x_866_; lean_object* v___x_867_; 
v_val_865_ = lean_ctor_get(v_proof_x3f_816_, 0);
lean_inc(v_val_865_);
lean_dec_ref_known(v_proof_x3f_816_, 1);
v___x_866_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__19, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__19_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__19);
v___x_867_ = l_Lean_mkApp4(v___x_866_, v_type_814_, v_type_x27_815_, v_val_865_, v___x_864_);
v___y_832_ = v___x_867_;
goto v___jp_831_;
}
v___jp_823_:
{
lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_829_; 
v___x_825_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_825_, 0, v_name_785_);
lean_ctor_set(v___x_825_, 1, v_a_819_);
lean_ctor_set(v___x_825_, 2, v___y_824_);
lean_ctor_set(v___x_825_, 3, v_source_786_);
v___x_826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_826_, 0, v___x_825_);
lean_ctor_set(v___x_826_, 1, v_boundSorts_787_);
v___x_827_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_827_, 0, v___x_826_);
if (v_isShared_822_ == 0)
{
lean_ctor_set(v___x_821_, 0, v___x_827_);
v___x_829_ = v___x_821_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_830_; 
v_reuseFailAlloc_830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_830_, 0, v___x_827_);
v___x_829_ = v_reuseFailAlloc_830_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
return v___x_829_;
}
}
v___jp_831_:
{
uint8_t v___x_833_; lean_object* v___x_834_; 
v___x_833_ = 1;
v___x_834_ = l_Lean_Meta_mkLambdaFVars(v_xs_789_, v___y_832_, v___x_817_, v___x_804_, v___x_817_, v___x_804_, v___x_833_, v___y_798_, v___y_799_, v___y_800_, v___y_801_);
lean_dec_ref(v_xs_789_);
if (lean_obj_tag(v___x_834_) == 0)
{
lean_object* v_toCold_835_; lean_object* v_options_836_; uint8_t v_hasTrace_837_; 
v_toCold_835_ = lean_ctor_get(v___y_800_, 0);
v_options_836_ = lean_ctor_get(v_toCold_835_, 2);
v_hasTrace_837_ = lean_ctor_get_uint8(v_options_836_, sizeof(void*)*1);
if (v_hasTrace_837_ == 0)
{
lean_object* v_a_838_; 
v_a_838_ = lean_ctor_get(v___x_834_, 0);
lean_inc(v_a_838_);
lean_dec_ref_known(v___x_834_, 1);
v___y_824_ = v_a_838_;
goto v___jp_823_;
}
else
{
lean_object* v_a_839_; lean_object* v_inheritedTraceOptions_840_; lean_object* v___x_841_; lean_object* v___x_842_; uint8_t v___x_843_; 
v_a_839_ = lean_ctor_get(v___x_834_, 0);
lean_inc(v_a_839_);
lean_dec_ref_known(v___x_834_, 1);
v_inheritedTraceOptions_840_ = lean_ctor_get(v_toCold_835_, 11);
v___x_841_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8));
v___x_842_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11);
v___x_843_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_840_, v_options_836_, v___x_842_);
if (v___x_843_ == 0)
{
v___y_824_ = v_a_839_;
goto v___jp_823_;
}
else
{
lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; 
v___x_844_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__13, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__13_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__13);
lean_inc(v_a_819_);
v___x_845_ = l_Lean_MessageData_ofExpr(v_a_819_);
v___x_846_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_846_, 0, v___x_844_);
lean_ctor_set(v___x_846_, 1, v___x_845_);
v___x_847_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(v___x_841_, v___x_846_, v___y_798_, v___y_799_, v___y_800_, v___y_801_);
if (lean_obj_tag(v___x_847_) == 0)
{
lean_dec_ref_known(v___x_847_, 1);
v___y_824_ = v_a_839_;
goto v___jp_823_;
}
else
{
lean_object* v_a_848_; lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_855_; 
lean_dec(v_a_839_);
lean_del_object(v___x_821_);
lean_dec(v_a_819_);
lean_dec_ref(v_boundSorts_787_);
lean_dec(v_source_786_);
lean_dec(v_name_785_);
v_a_848_ = lean_ctor_get(v___x_847_, 0);
v_isSharedCheck_855_ = !lean_is_exclusive(v___x_847_);
if (v_isSharedCheck_855_ == 0)
{
v___x_850_ = v___x_847_;
v_isShared_851_ = v_isSharedCheck_855_;
goto v_resetjp_849_;
}
else
{
lean_inc(v_a_848_);
lean_dec(v___x_847_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_855_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
lean_object* v___x_853_; 
if (v_isShared_851_ == 0)
{
v___x_853_ = v___x_850_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v_a_848_);
v___x_853_ = v_reuseFailAlloc_854_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
return v___x_853_;
}
}
}
}
}
}
else
{
lean_object* v_a_856_; lean_object* v___x_858_; uint8_t v_isShared_859_; uint8_t v_isSharedCheck_863_; 
lean_del_object(v___x_821_);
lean_dec(v_a_819_);
lean_dec_ref(v_boundSorts_787_);
lean_dec(v_source_786_);
lean_dec(v_name_785_);
v_a_856_ = lean_ctor_get(v___x_834_, 0);
v_isSharedCheck_863_ = !lean_is_exclusive(v___x_834_);
if (v_isSharedCheck_863_ == 0)
{
v___x_858_ = v___x_834_;
v_isShared_859_ = v_isSharedCheck_863_;
goto v_resetjp_857_;
}
else
{
lean_inc(v_a_856_);
lean_dec(v___x_834_);
v___x_858_ = lean_box(0);
v_isShared_859_ = v_isSharedCheck_863_;
goto v_resetjp_857_;
}
v_resetjp_857_:
{
lean_object* v___x_861_; 
if (v_isShared_859_ == 0)
{
v___x_861_ = v___x_858_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v_a_856_);
v___x_861_ = v_reuseFailAlloc_862_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
return v___x_861_;
}
}
}
}
}
}
else
{
lean_object* v_a_869_; lean_object* v___x_871_; uint8_t v_isShared_872_; uint8_t v_isSharedCheck_876_; 
lean_dec(v_proof_x3f_816_);
lean_dec_ref(v_type_x27_815_);
lean_dec_ref(v_type_814_);
lean_dec_ref(v_xs_789_);
lean_dec_ref(v_value_788_);
lean_dec_ref(v_boundSorts_787_);
lean_dec(v_source_786_);
lean_dec(v_name_785_);
v_a_869_ = lean_ctor_get(v___x_818_, 0);
v_isSharedCheck_876_ = !lean_is_exclusive(v___x_818_);
if (v_isSharedCheck_876_ == 0)
{
v___x_871_ = v___x_818_;
v_isShared_872_ = v_isSharedCheck_876_;
goto v_resetjp_870_;
}
else
{
lean_inc(v_a_869_);
lean_dec(v___x_818_);
v___x_871_ = lean_box(0);
v_isShared_872_ = v_isSharedCheck_876_;
goto v_resetjp_870_;
}
v_resetjp_870_:
{
lean_object* v___x_874_; 
if (v_isShared_872_ == 0)
{
v___x_874_ = v___x_871_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v_a_869_);
v___x_874_ = v_reuseFailAlloc_875_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
return v___x_874_;
}
}
}
}
else
{
lean_object* v___x_877_; lean_object* v___x_879_; 
lean_dec(v_proof_x3f_816_);
lean_dec_ref(v_type_x27_815_);
lean_dec_ref(v_type_814_);
lean_dec_ref(v_xs_789_);
lean_dec_ref(v_value_788_);
lean_dec_ref(v_boundSorts_787_);
lean_dec(v_source_786_);
lean_dec(v_name_785_);
v___x_877_ = lean_box(0);
if (v_isShared_813_ == 0)
{
lean_ctor_set(v___x_812_, 0, v___x_877_);
v___x_879_ = v___x_812_;
goto v_reusejp_878_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v___x_877_);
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
lean_dec_ref(v_xs_789_);
lean_dec_ref(v_value_788_);
lean_dec_ref(v_boundSorts_787_);
lean_dec(v_source_786_);
lean_dec(v_name_785_);
v_a_882_ = lean_ctor_get(v___x_809_, 0);
v_isSharedCheck_889_ = !lean_is_exclusive(v___x_809_);
if (v_isSharedCheck_889_ == 0)
{
v___x_884_ = v___x_809_;
v_isShared_885_ = v_isSharedCheck_889_;
goto v_resetjp_883_;
}
else
{
lean_inc(v_a_882_);
lean_dec(v___x_809_);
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
lean_dec_ref(v_xs_789_);
lean_dec_ref(v_value_788_);
lean_dec_ref(v_boundSorts_787_);
lean_dec(v_source_786_);
lean_dec(v_name_785_);
lean_dec_ref(v_rewrite_784_);
v_a_890_ = lean_ctor_get(v___x_807_, 0);
v_isSharedCheck_897_ = !lean_is_exclusive(v___x_807_);
if (v_isSharedCheck_897_ == 0)
{
v___x_892_ = v___x_807_;
v_isShared_893_ = v_isSharedCheck_897_;
goto v_resetjp_891_;
}
else
{
lean_inc(v_a_890_);
lean_dec(v___x_807_);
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
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___boxed(lean_object** _args){
lean_object* v___x_898_ = _args[0];
lean_object* v_rewrite_899_ = _args[1];
lean_object* v_name_900_ = _args[2];
lean_object* v_source_901_ = _args[3];
lean_object* v_boundSorts_902_ = _args[4];
lean_object* v_value_903_ = _args[5];
lean_object* v_xs_904_ = _args[6];
lean_object* v_body_905_ = _args[7];
lean_object* v___y_906_ = _args[8];
lean_object* v___y_907_ = _args[9];
lean_object* v___y_908_ = _args[10];
lean_object* v___y_909_ = _args[11];
lean_object* v___y_910_ = _args[12];
lean_object* v___y_911_ = _args[13];
lean_object* v___y_912_ = _args[14];
lean_object* v___y_913_ = _args[15];
lean_object* v___y_914_ = _args[16];
lean_object* v___y_915_ = _args[17];
lean_object* v___y_916_ = _args[18];
lean_object* v___y_917_ = _args[19];
_start:
{
lean_object* v_res_918_; 
v_res_918_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0(v___x_898_, v_rewrite_899_, v_name_900_, v_source_901_, v_boundSorts_902_, v_value_903_, v_xs_904_, v_body_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_, v___y_915_, v___y_916_);
lean_dec(v___y_916_);
lean_dec_ref(v___y_915_);
lean_dec(v___y_914_);
lean_dec_ref(v___y_913_);
lean_dec(v___y_912_);
lean_dec_ref(v___y_911_);
lean_dec(v___y_910_);
lean_dec_ref(v___y_909_);
lean_dec(v___y_908_);
lean_dec(v___y_907_);
lean_dec_ref(v___y_906_);
lean_dec(v___x_898_);
return v_res_918_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact(lean_object* v_rewrite_919_, lean_object* v_fact_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_, lean_object* v_a_925_, lean_object* v_a_926_, lean_object* v_a_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_){
_start:
{
lean_object* v_hyp_933_; lean_object* v_boundSorts_934_; lean_object* v_name_935_; lean_object* v_type_936_; lean_object* v_value_937_; lean_object* v_source_938_; lean_object* v_n_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___f_942_; lean_object* v___x_943_; uint8_t v___x_944_; lean_object* v___x_945_; 
v_hyp_933_ = lean_ctor_get(v_fact_920_, 0);
lean_inc_ref(v_hyp_933_);
v_boundSorts_934_ = lean_ctor_get(v_fact_920_, 1);
lean_inc_ref(v_boundSorts_934_);
lean_dec_ref(v_fact_920_);
v_name_935_ = lean_ctor_get(v_hyp_933_, 0);
lean_inc(v_name_935_);
v_type_936_ = lean_ctor_get(v_hyp_933_, 1);
lean_inc_ref(v_type_936_);
v_value_937_ = lean_ctor_get(v_hyp_933_, 2);
lean_inc_ref(v_value_937_);
v_source_938_ = lean_ctor_get(v_hyp_933_, 3);
lean_inc(v_source_938_);
lean_dec_ref(v_hyp_933_);
v_n_939_ = lean_array_get_size(v_boundSorts_934_);
v___x_940_ = lean_unsigned_to_nat(2u);
v___x_941_ = lean_nat_mul(v___x_940_, v_n_939_);
lean_inc(v___x_941_);
v___f_942_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___boxed), 20, 6);
lean_closure_set(v___f_942_, 0, v___x_941_);
lean_closure_set(v___f_942_, 1, v_rewrite_919_);
lean_closure_set(v___f_942_, 2, v_name_935_);
lean_closure_set(v___f_942_, 3, v_source_938_);
lean_closure_set(v___f_942_, 4, v_boundSorts_934_);
lean_closure_set(v___f_942_, 5, v_value_937_);
v___x_943_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_943_, 0, v___x_941_);
v___x_944_ = 0;
v___x_945_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg(v_type_936_, v___x_943_, v___f_942_, v___x_944_, v___x_944_, v_a_921_, v_a_922_, v_a_923_, v_a_924_, v_a_925_, v_a_926_, v_a_927_, v_a_928_, v_a_929_, v_a_930_, v_a_931_);
return v___x_945_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___boxed(lean_object* v_rewrite_946_, lean_object* v_fact_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_){
_start:
{
lean_object* v_res_960_; 
v_res_960_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact(v_rewrite_946_, v_fact_947_, v_a_948_, v_a_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_, v_a_958_);
lean_dec(v_a_958_);
lean_dec_ref(v_a_957_);
lean_dec(v_a_956_);
lean_dec_ref(v_a_955_);
lean_dec(v_a_954_);
lean_dec_ref(v_a_953_);
lean_dec(v_a_952_);
lean_dec_ref(v_a_951_);
lean_dec(v_a_950_);
lean_dec(v_a_949_);
lean_dec_ref(v_a_948_);
return v_res_960_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1(lean_object* v_cls_961_, lean_object* v_msg_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_){
_start:
{
lean_object* v___x_975_; 
v___x_975_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(v_cls_961_, v_msg_962_, v___y_970_, v___y_971_, v___y_972_, v___y_973_);
return v___x_975_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___boxed(lean_object* v_cls_976_, lean_object* v_msg_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_){
_start:
{
lean_object* v_res_990_; 
v_res_990_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1(v_cls_976_, v_msg_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_);
lean_dec(v___y_988_);
lean_dec_ref(v___y_987_);
lean_dec(v___y_986_);
lean_dec_ref(v___y_985_);
lean_dec(v___y_984_);
lean_dec_ref(v___y_983_);
lean_dec(v___y_982_);
lean_dec_ref(v___y_981_);
lean_dec(v___y_980_);
lean_dec(v___y_979_);
lean_dec_ref(v___y_978_);
return v_res_990_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; 
v___x_991_ = lean_unsigned_to_nat(32u);
v___x_992_ = lean_mk_empty_array_with_capacity(v___x_991_);
v___x_993_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_993_, 0, v___x_992_);
return v___x_993_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; 
v___x_994_ = ((size_t)5ULL);
v___x_995_ = lean_unsigned_to_nat(0u);
v___x_996_ = lean_unsigned_to_nat(32u);
v___x_997_ = lean_mk_empty_array_with_capacity(v___x_996_);
v___x_998_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0);
v___x_999_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_999_, 0, v___x_998_);
lean_ctor_set(v___x_999_, 1, v___x_997_);
lean_ctor_set(v___x_999_, 2, v___x_995_);
lean_ctor_set(v___x_999_, 3, v___x_995_);
lean_ctor_set_usize(v___x_999_, 4, v___x_994_);
return v___x_999_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(lean_object* v___y_1000_){
_start:
{
lean_object* v___x_1002_; lean_object* v_traceState_1003_; lean_object* v_traces_1004_; lean_object* v___x_1005_; lean_object* v_traceState_1006_; lean_object* v_env_1007_; lean_object* v_nextMacroScope_1008_; lean_object* v_ngen_1009_; lean_object* v_auxDeclNGen_1010_; lean_object* v_cache_1011_; lean_object* v_recordedDeps_1012_; lean_object* v_messages_1013_; lean_object* v_infoState_1014_; lean_object* v_snapshotTasks_1015_; lean_object* v___x_1017_; uint8_t v_isShared_1018_; uint8_t v_isSharedCheck_1034_; 
v___x_1002_ = lean_st_ref_get(v___y_1000_);
v_traceState_1003_ = lean_ctor_get(v___x_1002_, 4);
lean_inc_ref(v_traceState_1003_);
lean_dec(v___x_1002_);
v_traces_1004_ = lean_ctor_get(v_traceState_1003_, 0);
lean_inc_ref(v_traces_1004_);
lean_dec_ref(v_traceState_1003_);
v___x_1005_ = lean_st_ref_take(v___y_1000_);
v_traceState_1006_ = lean_ctor_get(v___x_1005_, 4);
v_env_1007_ = lean_ctor_get(v___x_1005_, 0);
v_nextMacroScope_1008_ = lean_ctor_get(v___x_1005_, 1);
v_ngen_1009_ = lean_ctor_get(v___x_1005_, 2);
v_auxDeclNGen_1010_ = lean_ctor_get(v___x_1005_, 3);
v_cache_1011_ = lean_ctor_get(v___x_1005_, 5);
v_recordedDeps_1012_ = lean_ctor_get(v___x_1005_, 6);
v_messages_1013_ = lean_ctor_get(v___x_1005_, 7);
v_infoState_1014_ = lean_ctor_get(v___x_1005_, 8);
v_snapshotTasks_1015_ = lean_ctor_get(v___x_1005_, 9);
v_isSharedCheck_1034_ = !lean_is_exclusive(v___x_1005_);
if (v_isSharedCheck_1034_ == 0)
{
v___x_1017_ = v___x_1005_;
v_isShared_1018_ = v_isSharedCheck_1034_;
goto v_resetjp_1016_;
}
else
{
lean_inc(v_snapshotTasks_1015_);
lean_inc(v_infoState_1014_);
lean_inc(v_messages_1013_);
lean_inc(v_recordedDeps_1012_);
lean_inc(v_cache_1011_);
lean_inc(v_traceState_1006_);
lean_inc(v_auxDeclNGen_1010_);
lean_inc(v_ngen_1009_);
lean_inc(v_nextMacroScope_1008_);
lean_inc(v_env_1007_);
lean_dec(v___x_1005_);
v___x_1017_ = lean_box(0);
v_isShared_1018_ = v_isSharedCheck_1034_;
goto v_resetjp_1016_;
}
v_resetjp_1016_:
{
uint64_t v_tid_1019_; lean_object* v___x_1021_; uint8_t v_isShared_1022_; uint8_t v_isSharedCheck_1032_; 
v_tid_1019_ = lean_ctor_get_uint64(v_traceState_1006_, sizeof(void*)*1);
v_isSharedCheck_1032_ = !lean_is_exclusive(v_traceState_1006_);
if (v_isSharedCheck_1032_ == 0)
{
lean_object* v_unused_1033_; 
v_unused_1033_ = lean_ctor_get(v_traceState_1006_, 0);
lean_dec(v_unused_1033_);
v___x_1021_ = v_traceState_1006_;
v_isShared_1022_ = v_isSharedCheck_1032_;
goto v_resetjp_1020_;
}
else
{
lean_dec(v_traceState_1006_);
v___x_1021_ = lean_box(0);
v_isShared_1022_ = v_isSharedCheck_1032_;
goto v_resetjp_1020_;
}
v_resetjp_1020_:
{
lean_object* v___x_1023_; lean_object* v___x_1025_; 
v___x_1023_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1);
if (v_isShared_1022_ == 0)
{
lean_ctor_set(v___x_1021_, 0, v___x_1023_);
v___x_1025_ = v___x_1021_;
goto v_reusejp_1024_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v___x_1023_);
lean_ctor_set_uint64(v_reuseFailAlloc_1031_, sizeof(void*)*1, v_tid_1019_);
v___x_1025_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1024_;
}
v_reusejp_1024_:
{
lean_object* v___x_1027_; 
if (v_isShared_1018_ == 0)
{
lean_ctor_set(v___x_1017_, 4, v___x_1025_);
v___x_1027_ = v___x_1017_;
goto v_reusejp_1026_;
}
else
{
lean_object* v_reuseFailAlloc_1030_; 
v_reuseFailAlloc_1030_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1030_, 0, v_env_1007_);
lean_ctor_set(v_reuseFailAlloc_1030_, 1, v_nextMacroScope_1008_);
lean_ctor_set(v_reuseFailAlloc_1030_, 2, v_ngen_1009_);
lean_ctor_set(v_reuseFailAlloc_1030_, 3, v_auxDeclNGen_1010_);
lean_ctor_set(v_reuseFailAlloc_1030_, 4, v___x_1025_);
lean_ctor_set(v_reuseFailAlloc_1030_, 5, v_cache_1011_);
lean_ctor_set(v_reuseFailAlloc_1030_, 6, v_recordedDeps_1012_);
lean_ctor_set(v_reuseFailAlloc_1030_, 7, v_messages_1013_);
lean_ctor_set(v_reuseFailAlloc_1030_, 8, v_infoState_1014_);
lean_ctor_set(v_reuseFailAlloc_1030_, 9, v_snapshotTasks_1015_);
v___x_1027_ = v_reuseFailAlloc_1030_;
goto v_reusejp_1026_;
}
v_reusejp_1026_:
{
lean_object* v___x_1028_; lean_object* v___x_1029_; 
v___x_1028_ = lean_st_ref_put(v___y_1000_, v___x_1027_);
v___x_1029_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1029_, 0, v_traces_1004_);
return v___x_1029_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___boxed(lean_object* v___y_1035_, lean_object* v___y_1036_){
_start:
{
lean_object* v_res_1037_; 
v_res_1037_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_1035_);
lean_dec(v___y_1035_);
return v_res_1037_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1(lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
lean_object* v___x_1050_; 
v___x_1050_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_1048_);
return v___x_1050_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___boxed(lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_){
_start:
{
lean_object* v_res_1063_; 
v_res_1063_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1(v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_);
lean_dec(v___y_1061_);
lean_dec_ref(v___y_1060_);
lean_dec(v___y_1059_);
lean_dec_ref(v___y_1058_);
lean_dec(v___y_1057_);
lean_dec_ref(v___y_1056_);
lean_dec(v___y_1055_);
lean_dec_ref(v___y_1054_);
lean_dec(v___y_1053_);
lean_dec(v___y_1052_);
lean_dec_ref(v___y_1051_);
return v_res_1063_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(lean_object* v_opts_1064_, lean_object* v_opt_1065_){
_start:
{
lean_object* v_name_1066_; lean_object* v_defValue_1067_; lean_object* v_map_1068_; lean_object* v___x_1069_; 
v_name_1066_ = lean_ctor_get(v_opt_1065_, 0);
v_defValue_1067_ = lean_ctor_get(v_opt_1065_, 1);
v_map_1068_ = lean_ctor_get(v_opts_1064_, 0);
v___x_1069_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1068_, v_name_1066_);
if (lean_obj_tag(v___x_1069_) == 0)
{
uint8_t v___x_1070_; 
v___x_1070_ = lean_unbox(v_defValue_1067_);
return v___x_1070_;
}
else
{
lean_object* v_val_1071_; 
v_val_1071_ = lean_ctor_get(v___x_1069_, 0);
lean_inc(v_val_1071_);
lean_dec_ref_known(v___x_1069_, 1);
if (lean_obj_tag(v_val_1071_) == 1)
{
uint8_t v_v_1072_; 
v_v_1072_ = lean_ctor_get_uint8(v_val_1071_, 0);
lean_dec_ref_known(v_val_1071_, 0);
return v_v_1072_;
}
else
{
uint8_t v___x_1073_; 
lean_dec(v_val_1071_);
v___x_1073_ = lean_unbox(v_defValue_1067_);
return v___x_1073_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2___boxed(lean_object* v_opts_1074_, lean_object* v_opt_1075_){
_start:
{
uint8_t v_res_1076_; lean_object* v_r_1077_; 
v_res_1076_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1074_, v_opt_1075_);
lean_dec_ref(v_opt_1075_);
lean_dec_ref(v_opts_1074_);
v_r_1077_ = lean_box(v_res_1076_);
return v_r_1077_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1079_; lean_object* v___x_1080_; 
v___x_1079_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__0));
v___x_1080_ = l_Lean_stringToMessageData(v___x_1079_);
return v___x_1080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0(lean_object* v_x_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_){
_start:
{
lean_object* v___x_1094_; lean_object* v___x_1095_; 
v___x_1094_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1);
v___x_1095_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1095_, 0, v___x_1094_);
return v___x_1095_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___boxed(lean_object* v_x_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_){
_start:
{
lean_object* v_res_1109_; 
v_res_1109_ = l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0(v_x_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_);
lean_dec(v___y_1107_);
lean_dec_ref(v___y_1106_);
lean_dec(v___y_1105_);
lean_dec_ref(v___y_1104_);
lean_dec(v___y_1103_);
lean_dec_ref(v___y_1102_);
lean_dec(v___y_1101_);
lean_dec_ref(v___y_1100_);
lean_dec(v___y_1099_);
lean_dec(v___y_1098_);
lean_dec_ref(v___y_1097_);
lean_dec_ref(v_x_1096_);
return v_res_1109_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0(lean_object* v_dsimpMethods_1110_, lean_object* v_dsimpConfig_1111_, lean_object* v_simpMethods_1112_, lean_object* v_simpConfig_1113_, lean_object* v_type_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_){
_start:
{
uint8_t v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1127_ = 0;
v___x_1128_ = lean_box(0);
v___x_1129_ = lean_box(6);
lean_inc_ref(v_type_1114_);
v___x_1130_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1130_, 0, v___x_1128_);
lean_ctor_set(v___x_1130_, 1, v_type_1114_);
lean_ctor_set(v___x_1130_, 2, v_type_1114_);
lean_ctor_set(v___x_1130_, 3, v___x_1129_);
v___x_1131_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(v___x_1127_, v_dsimpMethods_1110_, v_dsimpConfig_1111_, v___x_1130_, v___y_1116_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_);
if (lean_obj_tag(v___x_1131_) == 0)
{
lean_object* v_a_1132_; lean_object* v_type_1133_; uint8_t v___x_1134_; lean_object* v___x_1135_; 
v_a_1132_ = lean_ctor_get(v___x_1131_, 0);
lean_inc(v_a_1132_);
lean_dec_ref_known(v___x_1131_, 1);
v_type_1133_ = lean_ctor_get(v_a_1132_, 1);
lean_inc_ref_n(v_type_1133_, 2);
lean_dec(v_a_1132_);
v___x_1134_ = 0;
v___x_1135_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg(v___x_1134_, v_simpMethods_1112_, v_simpConfig_1113_, v_type_1133_, v___y_1116_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_);
if (lean_obj_tag(v___x_1135_) == 0)
{
lean_object* v_a_1136_; lean_object* v___x_1138_; uint8_t v_isShared_1139_; uint8_t v_isSharedCheck_1152_; 
v_a_1136_ = lean_ctor_get(v___x_1135_, 0);
v_isSharedCheck_1152_ = !lean_is_exclusive(v___x_1135_);
if (v_isSharedCheck_1152_ == 0)
{
v___x_1138_ = v___x_1135_;
v_isShared_1139_ = v_isSharedCheck_1152_;
goto v_resetjp_1137_;
}
else
{
lean_inc(v_a_1136_);
lean_dec(v___x_1135_);
v___x_1138_ = lean_box(0);
v_isShared_1139_ = v_isSharedCheck_1152_;
goto v_resetjp_1137_;
}
v_resetjp_1137_:
{
if (lean_obj_tag(v_a_1136_) == 0)
{
lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1143_; 
lean_dec_ref_known(v_a_1136_, 0);
v___x_1140_ = lean_box(0);
lean_inc_ref(v_type_1133_);
v___x_1141_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1141_, 0, v_type_1133_);
lean_ctor_set(v___x_1141_, 1, v_type_1133_);
lean_ctor_set(v___x_1141_, 2, v___x_1140_);
if (v_isShared_1139_ == 0)
{
lean_ctor_set(v___x_1138_, 0, v___x_1141_);
v___x_1143_ = v___x_1138_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1144_; 
v_reuseFailAlloc_1144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1144_, 0, v___x_1141_);
v___x_1143_ = v_reuseFailAlloc_1144_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
return v___x_1143_;
}
}
else
{
lean_object* v_e_x27_1145_; lean_object* v_proof_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1150_; 
v_e_x27_1145_ = lean_ctor_get(v_a_1136_, 0);
lean_inc_ref(v_e_x27_1145_);
v_proof_1146_ = lean_ctor_get(v_a_1136_, 1);
lean_inc_ref(v_proof_1146_);
lean_dec_ref_known(v_a_1136_, 2);
v___x_1147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1147_, 0, v_proof_1146_);
v___x_1148_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1148_, 0, v_type_1133_);
lean_ctor_set(v___x_1148_, 1, v_e_x27_1145_);
lean_ctor_set(v___x_1148_, 2, v___x_1147_);
if (v_isShared_1139_ == 0)
{
lean_ctor_set(v___x_1138_, 0, v___x_1148_);
v___x_1150_ = v___x_1138_;
goto v_reusejp_1149_;
}
else
{
lean_object* v_reuseFailAlloc_1151_; 
v_reuseFailAlloc_1151_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1151_, 0, v___x_1148_);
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
lean_object* v_a_1153_; lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1160_; 
lean_dec_ref(v_type_1133_);
v_a_1153_ = lean_ctor_get(v___x_1135_, 0);
v_isSharedCheck_1160_ = !lean_is_exclusive(v___x_1135_);
if (v_isSharedCheck_1160_ == 0)
{
v___x_1155_ = v___x_1135_;
v_isShared_1156_ = v_isSharedCheck_1160_;
goto v_resetjp_1154_;
}
else
{
lean_inc(v_a_1153_);
lean_dec(v___x_1135_);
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
lean_object* v_a_1161_; lean_object* v___x_1163_; uint8_t v_isShared_1164_; uint8_t v_isSharedCheck_1168_; 
lean_dec_ref(v_simpConfig_1113_);
lean_dec_ref(v_simpMethods_1112_);
v_a_1161_ = lean_ctor_get(v___x_1131_, 0);
v_isSharedCheck_1168_ = !lean_is_exclusive(v___x_1131_);
if (v_isSharedCheck_1168_ == 0)
{
v___x_1163_ = v___x_1131_;
v_isShared_1164_ = v_isSharedCheck_1168_;
goto v_resetjp_1162_;
}
else
{
lean_inc(v_a_1161_);
lean_dec(v___x_1131_);
v___x_1163_ = lean_box(0);
v_isShared_1164_ = v_isSharedCheck_1168_;
goto v_resetjp_1162_;
}
v_resetjp_1162_:
{
lean_object* v___x_1166_; 
if (v_isShared_1164_ == 0)
{
v___x_1166_ = v___x_1163_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v_a_1161_);
v___x_1166_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
return v___x_1166_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0___boxed(lean_object** _args){
lean_object* v_dsimpMethods_1169_ = _args[0];
lean_object* v_dsimpConfig_1170_ = _args[1];
lean_object* v_simpMethods_1171_ = _args[2];
lean_object* v_simpConfig_1172_ = _args[3];
lean_object* v_type_1173_ = _args[4];
lean_object* v___y_1174_ = _args[5];
lean_object* v___y_1175_ = _args[6];
lean_object* v___y_1176_ = _args[7];
lean_object* v___y_1177_ = _args[8];
lean_object* v___y_1178_ = _args[9];
lean_object* v___y_1179_ = _args[10];
lean_object* v___y_1180_ = _args[11];
lean_object* v___y_1181_ = _args[12];
lean_object* v___y_1182_ = _args[13];
lean_object* v___y_1183_ = _args[14];
lean_object* v___y_1184_ = _args[15];
lean_object* v___y_1185_ = _args[16];
_start:
{
lean_object* v_res_1186_; 
v_res_1186_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0(v_dsimpMethods_1169_, v_dsimpConfig_1170_, v_simpMethods_1171_, v_simpConfig_1172_, v_type_1173_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_);
lean_dec(v___y_1184_);
lean_dec_ref(v___y_1183_);
lean_dec(v___y_1182_);
lean_dec_ref(v___y_1181_);
lean_dec(v___y_1180_);
lean_dec_ref(v___y_1179_);
lean_dec(v___y_1178_);
lean_dec_ref(v___y_1177_);
lean_dec(v___y_1176_);
lean_dec(v___y_1175_);
lean_dec_ref(v___y_1174_);
return v_res_1186_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(lean_object* v_dsimpMethods_1187_, lean_object* v_dsimpConfig_1188_, lean_object* v_simpMethods_1189_, lean_object* v_simpConfig_1190_, lean_object* v_as_1191_, size_t v_i_1192_, size_t v_stop_1193_, lean_object* v_b_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_){
_start:
{
lean_object* v_a_1208_; uint8_t v___x_1212_; 
v___x_1212_ = lean_usize_dec_eq(v_i_1192_, v_stop_1193_);
if (v___x_1212_ == 0)
{
lean_object* v___f_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; 
lean_inc_ref(v_simpConfig_1190_);
lean_inc_ref(v_simpMethods_1189_);
lean_inc_ref(v_dsimpConfig_1188_);
lean_inc_ref(v_dsimpMethods_1187_);
v___f_1213_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0___boxed), 17, 4);
lean_closure_set(v___f_1213_, 0, v_dsimpMethods_1187_);
lean_closure_set(v___f_1213_, 1, v_dsimpConfig_1188_);
lean_closure_set(v___f_1213_, 2, v_simpMethods_1189_);
lean_closure_set(v___f_1213_, 3, v_simpConfig_1190_);
v___x_1214_ = lean_array_uget_borrowed(v_as_1191_, v_i_1192_);
lean_inc(v___x_1214_);
v___x_1215_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact(v___f_1213_, v___x_1214_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_);
if (lean_obj_tag(v___x_1215_) == 0)
{
lean_object* v_a_1216_; 
v_a_1216_ = lean_ctor_get(v___x_1215_, 0);
lean_inc(v_a_1216_);
lean_dec_ref_known(v___x_1215_, 1);
if (lean_obj_tag(v_a_1216_) == 0)
{
v_a_1208_ = v_b_1194_;
goto v___jp_1207_;
}
else
{
lean_object* v_val_1217_; lean_object* v___x_1218_; 
v_val_1217_ = lean_ctor_get(v_a_1216_, 0);
lean_inc(v_val_1217_);
lean_dec_ref_known(v_a_1216_, 1);
v___x_1218_ = lean_array_push(v_b_1194_, v_val_1217_);
v_a_1208_ = v___x_1218_;
goto v___jp_1207_;
}
}
else
{
lean_object* v_a_1219_; lean_object* v___x_1221_; uint8_t v_isShared_1222_; uint8_t v_isSharedCheck_1226_; 
lean_dec_ref(v_b_1194_);
lean_dec_ref(v_simpConfig_1190_);
lean_dec_ref(v_simpMethods_1189_);
lean_dec_ref(v_dsimpConfig_1188_);
lean_dec_ref(v_dsimpMethods_1187_);
v_a_1219_ = lean_ctor_get(v___x_1215_, 0);
v_isSharedCheck_1226_ = !lean_is_exclusive(v___x_1215_);
if (v_isSharedCheck_1226_ == 0)
{
v___x_1221_ = v___x_1215_;
v_isShared_1222_ = v_isSharedCheck_1226_;
goto v_resetjp_1220_;
}
else
{
lean_inc(v_a_1219_);
lean_dec(v___x_1215_);
v___x_1221_ = lean_box(0);
v_isShared_1222_ = v_isSharedCheck_1226_;
goto v_resetjp_1220_;
}
v_resetjp_1220_:
{
lean_object* v___x_1224_; 
if (v_isShared_1222_ == 0)
{
v___x_1224_ = v___x_1221_;
goto v_reusejp_1223_;
}
else
{
lean_object* v_reuseFailAlloc_1225_; 
v_reuseFailAlloc_1225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1225_, 0, v_a_1219_);
v___x_1224_ = v_reuseFailAlloc_1225_;
goto v_reusejp_1223_;
}
v_reusejp_1223_:
{
return v___x_1224_;
}
}
}
}
else
{
lean_object* v___x_1227_; 
lean_dec_ref(v_simpConfig_1190_);
lean_dec_ref(v_simpMethods_1189_);
lean_dec_ref(v_dsimpConfig_1188_);
lean_dec_ref(v_dsimpMethods_1187_);
v___x_1227_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1227_, 0, v_b_1194_);
return v___x_1227_;
}
v___jp_1207_:
{
size_t v___x_1209_; size_t v___x_1210_; 
v___x_1209_ = ((size_t)1ULL);
v___x_1210_ = lean_usize_add(v_i_1192_, v___x_1209_);
v_i_1192_ = v___x_1210_;
v_b_1194_ = v_a_1208_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___boxed(lean_object** _args){
lean_object* v_dsimpMethods_1228_ = _args[0];
lean_object* v_dsimpConfig_1229_ = _args[1];
lean_object* v_simpMethods_1230_ = _args[2];
lean_object* v_simpConfig_1231_ = _args[3];
lean_object* v_as_1232_ = _args[4];
lean_object* v_i_1233_ = _args[5];
lean_object* v_stop_1234_ = _args[6];
lean_object* v_b_1235_ = _args[7];
lean_object* v___y_1236_ = _args[8];
lean_object* v___y_1237_ = _args[9];
lean_object* v___y_1238_ = _args[10];
lean_object* v___y_1239_ = _args[11];
lean_object* v___y_1240_ = _args[12];
lean_object* v___y_1241_ = _args[13];
lean_object* v___y_1242_ = _args[14];
lean_object* v___y_1243_ = _args[15];
lean_object* v___y_1244_ = _args[16];
lean_object* v___y_1245_ = _args[17];
lean_object* v___y_1246_ = _args[18];
lean_object* v___y_1247_ = _args[19];
_start:
{
size_t v_i_boxed_1248_; size_t v_stop_boxed_1249_; lean_object* v_res_1250_; 
v_i_boxed_1248_ = lean_unbox_usize(v_i_1233_);
lean_dec(v_i_1233_);
v_stop_boxed_1249_ = lean_unbox_usize(v_stop_1234_);
lean_dec(v_stop_1234_);
v_res_1250_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(v_dsimpMethods_1228_, v_dsimpConfig_1229_, v_simpMethods_1230_, v_simpConfig_1231_, v_as_1232_, v_i_boxed_1248_, v_stop_boxed_1249_, v_b_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_);
lean_dec(v___y_1246_);
lean_dec_ref(v___y_1245_);
lean_dec(v___y_1244_);
lean_dec_ref(v___y_1243_);
lean_dec(v___y_1242_);
lean_dec_ref(v___y_1241_);
lean_dec(v___y_1240_);
lean_dec_ref(v___y_1239_);
lean_dec(v___y_1238_);
lean_dec(v___y_1237_);
lean_dec_ref(v___y_1236_);
lean_dec_ref(v_as_1232_);
return v_res_1250_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0(lean_object* v_dsimpMethods_1253_, lean_object* v_dsimpConfig_1254_, lean_object* v_simpMethods_1255_, lean_object* v_simpConfig_1256_, lean_object* v_as_1257_, lean_object* v_start_1258_, lean_object* v_stop_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_){
_start:
{
lean_object* v___x_1272_; uint8_t v___x_1273_; 
v___x_1272_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0___closed__0));
v___x_1273_ = lean_nat_dec_lt(v_start_1258_, v_stop_1259_);
if (v___x_1273_ == 0)
{
lean_object* v___x_1274_; 
lean_dec_ref(v_simpConfig_1256_);
lean_dec_ref(v_simpMethods_1255_);
lean_dec_ref(v_dsimpConfig_1254_);
lean_dec_ref(v_dsimpMethods_1253_);
v___x_1274_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1272_);
return v___x_1274_;
}
else
{
lean_object* v___x_1275_; uint8_t v___x_1276_; 
v___x_1275_ = lean_array_get_size(v_as_1257_);
v___x_1276_ = lean_nat_dec_le(v_stop_1259_, v___x_1275_);
if (v___x_1276_ == 0)
{
uint8_t v___x_1277_; 
v___x_1277_ = lean_nat_dec_lt(v_start_1258_, v___x_1275_);
if (v___x_1277_ == 0)
{
lean_object* v___x_1278_; 
lean_dec_ref(v_simpConfig_1256_);
lean_dec_ref(v_simpMethods_1255_);
lean_dec_ref(v_dsimpConfig_1254_);
lean_dec_ref(v_dsimpMethods_1253_);
v___x_1278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1278_, 0, v___x_1272_);
return v___x_1278_;
}
else
{
size_t v___x_1279_; size_t v___x_1280_; lean_object* v___x_1281_; 
v___x_1279_ = lean_usize_of_nat(v_start_1258_);
v___x_1280_ = lean_usize_of_nat(v___x_1275_);
v___x_1281_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(v_dsimpMethods_1253_, v_dsimpConfig_1254_, v_simpMethods_1255_, v_simpConfig_1256_, v_as_1257_, v___x_1279_, v___x_1280_, v___x_1272_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_);
return v___x_1281_;
}
}
else
{
size_t v___x_1282_; size_t v___x_1283_; lean_object* v___x_1284_; 
v___x_1282_ = lean_usize_of_nat(v_start_1258_);
v___x_1283_ = lean_usize_of_nat(v_stop_1259_);
v___x_1284_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(v_dsimpMethods_1253_, v_dsimpConfig_1254_, v_simpMethods_1255_, v_simpConfig_1256_, v_as_1257_, v___x_1282_, v___x_1283_, v___x_1272_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_);
return v___x_1284_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0___boxed(lean_object** _args){
lean_object* v_dsimpMethods_1285_ = _args[0];
lean_object* v_dsimpConfig_1286_ = _args[1];
lean_object* v_simpMethods_1287_ = _args[2];
lean_object* v_simpConfig_1288_ = _args[3];
lean_object* v_as_1289_ = _args[4];
lean_object* v_start_1290_ = _args[5];
lean_object* v_stop_1291_ = _args[6];
lean_object* v___y_1292_ = _args[7];
lean_object* v___y_1293_ = _args[8];
lean_object* v___y_1294_ = _args[9];
lean_object* v___y_1295_ = _args[10];
lean_object* v___y_1296_ = _args[11];
lean_object* v___y_1297_ = _args[12];
lean_object* v___y_1298_ = _args[13];
lean_object* v___y_1299_ = _args[14];
lean_object* v___y_1300_ = _args[15];
lean_object* v___y_1301_ = _args[16];
lean_object* v___y_1302_ = _args[17];
lean_object* v___y_1303_ = _args[18];
_start:
{
lean_object* v_res_1304_; 
v_res_1304_ = l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0(v_dsimpMethods_1285_, v_dsimpConfig_1286_, v_simpMethods_1287_, v_simpConfig_1288_, v_as_1289_, v_start_1290_, v_stop_1291_, v___y_1292_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_);
lean_dec(v___y_1302_);
lean_dec_ref(v___y_1301_);
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1299_);
lean_dec(v___y_1298_);
lean_dec_ref(v___y_1297_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1295_);
lean_dec(v___y_1294_);
lean_dec(v___y_1293_);
lean_dec_ref(v___y_1292_);
lean_dec(v_stop_1291_);
lean_dec(v_start_1290_);
lean_dec_ref(v_as_1289_);
return v_res_1304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1(lean_object* v_quantifiedFacts_1305_, lean_object* v_dsimpMethods_1306_, lean_object* v_dsimpConfig_1307_, lean_object* v_simpMethods_1308_, lean_object* v_simpConfig_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_){
_start:
{
lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1322_ = lean_unsigned_to_nat(0u);
v___x_1323_ = lean_array_get_size(v_quantifiedFacts_1305_);
v___x_1324_ = l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0(v_dsimpMethods_1306_, v_dsimpConfig_1307_, v_simpMethods_1308_, v_simpConfig_1309_, v_quantifiedFacts_1305_, v___x_1322_, v___x_1323_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_);
return v___x_1324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1___boxed(lean_object** _args){
lean_object* v_quantifiedFacts_1325_ = _args[0];
lean_object* v_dsimpMethods_1326_ = _args[1];
lean_object* v_dsimpConfig_1327_ = _args[2];
lean_object* v_simpMethods_1328_ = _args[3];
lean_object* v_simpConfig_1329_ = _args[4];
lean_object* v___y_1330_ = _args[5];
lean_object* v___y_1331_ = _args[6];
lean_object* v___y_1332_ = _args[7];
lean_object* v___y_1333_ = _args[8];
lean_object* v___y_1334_ = _args[9];
lean_object* v___y_1335_ = _args[10];
lean_object* v___y_1336_ = _args[11];
lean_object* v___y_1337_ = _args[12];
lean_object* v___y_1338_ = _args[13];
lean_object* v___y_1339_ = _args[14];
lean_object* v___y_1340_ = _args[15];
lean_object* v___y_1341_ = _args[16];
_start:
{
lean_object* v_res_1342_; 
v_res_1342_ = l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1(v_quantifiedFacts_1325_, v_dsimpMethods_1326_, v_dsimpConfig_1327_, v_simpMethods_1328_, v_simpConfig_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_);
lean_dec(v___y_1340_);
lean_dec_ref(v___y_1339_);
lean_dec(v___y_1338_);
lean_dec_ref(v___y_1337_);
lean_dec(v___y_1336_);
lean_dec_ref(v___y_1335_);
lean_dec(v___y_1334_);
lean_dec_ref(v___y_1333_);
lean_dec(v___y_1332_);
lean_dec(v___y_1331_);
lean_dec_ref(v___y_1330_);
lean_dec_ref(v_quantifiedFacts_1325_);
return v_res_1342_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(lean_object* v_x_1343_){
_start:
{
if (lean_obj_tag(v_x_1343_) == 0)
{
lean_object* v_a_1345_; lean_object* v___x_1347_; uint8_t v_isShared_1348_; uint8_t v_isSharedCheck_1352_; 
v_a_1345_ = lean_ctor_get(v_x_1343_, 0);
v_isSharedCheck_1352_ = !lean_is_exclusive(v_x_1343_);
if (v_isSharedCheck_1352_ == 0)
{
v___x_1347_ = v_x_1343_;
v_isShared_1348_ = v_isSharedCheck_1352_;
goto v_resetjp_1346_;
}
else
{
lean_inc(v_a_1345_);
lean_dec(v_x_1343_);
v___x_1347_ = lean_box(0);
v_isShared_1348_ = v_isSharedCheck_1352_;
goto v_resetjp_1346_;
}
v_resetjp_1346_:
{
lean_object* v___x_1350_; 
if (v_isShared_1348_ == 0)
{
lean_ctor_set_tag(v___x_1347_, 1);
v___x_1350_ = v___x_1347_;
goto v_reusejp_1349_;
}
else
{
lean_object* v_reuseFailAlloc_1351_; 
v_reuseFailAlloc_1351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1351_, 0, v_a_1345_);
v___x_1350_ = v_reuseFailAlloc_1351_;
goto v_reusejp_1349_;
}
v_reusejp_1349_:
{
return v___x_1350_;
}
}
}
else
{
lean_object* v_a_1353_; lean_object* v___x_1355_; uint8_t v_isShared_1356_; uint8_t v_isSharedCheck_1360_; 
v_a_1353_ = lean_ctor_get(v_x_1343_, 0);
v_isSharedCheck_1360_ = !lean_is_exclusive(v_x_1343_);
if (v_isSharedCheck_1360_ == 0)
{
v___x_1355_ = v_x_1343_;
v_isShared_1356_ = v_isSharedCheck_1360_;
goto v_resetjp_1354_;
}
else
{
lean_inc(v_a_1353_);
lean_dec(v_x_1343_);
v___x_1355_ = lean_box(0);
v_isShared_1356_ = v_isSharedCheck_1360_;
goto v_resetjp_1354_;
}
v_resetjp_1354_:
{
lean_object* v___x_1358_; 
if (v_isShared_1356_ == 0)
{
lean_ctor_set_tag(v___x_1355_, 0);
v___x_1358_ = v___x_1355_;
goto v_reusejp_1357_;
}
else
{
lean_object* v_reuseFailAlloc_1359_; 
v_reuseFailAlloc_1359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1359_, 0, v_a_1353_);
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
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg___boxed(lean_object* v_x_1361_, lean_object* v___y_1362_){
_start:
{
lean_object* v_res_1363_; 
v_res_1363_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_x_1361_);
return v_res_1363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(lean_object* v_opts_1364_, lean_object* v_opt_1365_){
_start:
{
lean_object* v_name_1366_; lean_object* v_defValue_1367_; lean_object* v_map_1368_; lean_object* v___x_1369_; 
v_name_1366_ = lean_ctor_get(v_opt_1365_, 0);
v_defValue_1367_ = lean_ctor_get(v_opt_1365_, 1);
v_map_1368_ = lean_ctor_get(v_opts_1364_, 0);
v___x_1369_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1368_, v_name_1366_);
if (lean_obj_tag(v___x_1369_) == 0)
{
lean_inc(v_defValue_1367_);
return v_defValue_1367_;
}
else
{
lean_object* v_val_1370_; 
v_val_1370_ = lean_ctor_get(v___x_1369_, 0);
lean_inc(v_val_1370_);
lean_dec_ref_known(v___x_1369_, 1);
if (lean_obj_tag(v_val_1370_) == 3)
{
lean_object* v_v_1371_; 
v_v_1371_ = lean_ctor_get(v_val_1370_, 0);
lean_inc(v_v_1371_);
lean_dec_ref_known(v_val_1370_, 1);
return v_v_1371_;
}
else
{
lean_dec(v_val_1370_);
lean_inc(v_defValue_1367_);
return v_defValue_1367_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7___boxed(lean_object* v_opts_1372_, lean_object* v_opt_1373_){
_start:
{
lean_object* v_res_1374_; 
v_res_1374_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1372_, v_opt_1373_);
lean_dec_ref(v_opt_1373_);
lean_dec_ref(v_opts_1372_);
return v_res_1374_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6(lean_object* v_e_1375_){
_start:
{
if (lean_obj_tag(v_e_1375_) == 0)
{
uint8_t v___x_1376_; 
v___x_1376_ = 2;
return v___x_1376_;
}
else
{
uint8_t v___x_1377_; 
v___x_1377_ = 0;
return v___x_1377_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6___boxed(lean_object* v_e_1378_){
_start:
{
uint8_t v_res_1379_; lean_object* v_r_1380_; 
v_res_1379_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6(v_e_1378_);
lean_dec_ref(v_e_1378_);
v_r_1380_ = lean_box(v_res_1379_);
return v_r_1380_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5(size_t v_sz_1381_, size_t v_i_1382_, lean_object* v_bs_1383_){
_start:
{
uint8_t v___x_1384_; 
v___x_1384_ = lean_usize_dec_lt(v_i_1382_, v_sz_1381_);
if (v___x_1384_ == 0)
{
return v_bs_1383_;
}
else
{
lean_object* v_v_1385_; lean_object* v_msg_1386_; lean_object* v___x_1387_; lean_object* v_bs_x27_1388_; size_t v___x_1389_; size_t v___x_1390_; lean_object* v___x_1391_; 
v_v_1385_ = lean_array_uget_borrowed(v_bs_1383_, v_i_1382_);
v_msg_1386_ = lean_ctor_get(v_v_1385_, 1);
lean_inc_ref(v_msg_1386_);
v___x_1387_ = lean_unsigned_to_nat(0u);
v_bs_x27_1388_ = lean_array_uset(v_bs_1383_, v_i_1382_, v___x_1387_);
v___x_1389_ = ((size_t)1ULL);
v___x_1390_ = lean_usize_add(v_i_1382_, v___x_1389_);
v___x_1391_ = lean_array_uset(v_bs_x27_1388_, v_i_1382_, v_msg_1386_);
v_i_1382_ = v___x_1390_;
v_bs_1383_ = v___x_1391_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5___boxed(lean_object* v_sz_1393_, lean_object* v_i_1394_, lean_object* v_bs_1395_){
_start:
{
size_t v_sz_boxed_1396_; size_t v_i_boxed_1397_; lean_object* v_res_1398_; 
v_sz_boxed_1396_ = lean_unbox_usize(v_sz_1393_);
lean_dec(v_sz_1393_);
v_i_boxed_1397_ = lean_unbox_usize(v_i_1394_);
lean_dec(v_i_1394_);
v_res_1398_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5(v_sz_boxed_1396_, v_i_boxed_1397_, v_bs_1395_);
return v_res_1398_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(lean_object* v_oldTraces_1399_, lean_object* v_data_1400_, lean_object* v_ref_1401_, lean_object* v_msg_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_){
_start:
{
lean_object* v_toCold_1408_; lean_object* v_currRecDepth_1409_; lean_object* v_ref_1410_; uint16_t v_optionFlags_1411_; uint8_t v_suppressElabErrors_1412_; uint8_t v_checkDeprecated_1413_; uint8_t v_isRecordingDeps_1414_; lean_object* v_ref_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v_traceState_1418_; lean_object* v_traces_1419_; lean_object* v___x_1420_; size_t v_sz_1421_; size_t v___x_1422_; lean_object* v___x_1423_; lean_object* v_msg_1424_; lean_object* v___x_1425_; lean_object* v_a_1426_; lean_object* v___x_1428_; uint8_t v_isShared_1429_; uint8_t v_isSharedCheck_1464_; 
v_toCold_1408_ = lean_ctor_get(v___y_1405_, 0);
v_currRecDepth_1409_ = lean_ctor_get(v___y_1405_, 1);
v_ref_1410_ = lean_ctor_get(v___y_1405_, 2);
v_optionFlags_1411_ = lean_ctor_get_uint16(v___y_1405_, sizeof(void*)*3);
v_suppressElabErrors_1412_ = lean_ctor_get_uint8(v___y_1405_, sizeof(void*)*3 + 2);
v_checkDeprecated_1413_ = lean_ctor_get_uint8(v___y_1405_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1414_ = lean_ctor_get_uint8(v___y_1405_, sizeof(void*)*3 + 4);
v_ref_1415_ = l_Lean_replaceRef(v_ref_1401_, v_ref_1410_);
lean_inc(v_currRecDepth_1409_);
lean_inc_ref(v_toCold_1408_);
v___x_1416_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1416_, 0, v_toCold_1408_);
lean_ctor_set(v___x_1416_, 1, v_currRecDepth_1409_);
lean_ctor_set(v___x_1416_, 2, v_ref_1415_);
lean_ctor_set_uint16(v___x_1416_, sizeof(void*)*3, v_optionFlags_1411_);
lean_ctor_set_uint8(v___x_1416_, sizeof(void*)*3 + 2, v_suppressElabErrors_1412_);
lean_ctor_set_uint8(v___x_1416_, sizeof(void*)*3 + 3, v_checkDeprecated_1413_);
lean_ctor_set_uint8(v___x_1416_, sizeof(void*)*3 + 4, v_isRecordingDeps_1414_);
v___x_1417_ = lean_st_ref_get(v___y_1406_);
v_traceState_1418_ = lean_ctor_get(v___x_1417_, 4);
lean_inc_ref(v_traceState_1418_);
lean_dec(v___x_1417_);
v_traces_1419_ = lean_ctor_get(v_traceState_1418_, 0);
lean_inc_ref(v_traces_1419_);
lean_dec_ref(v_traceState_1418_);
v___x_1420_ = l_Lean_PersistentArray_toArray___redArg(v_traces_1419_);
lean_dec_ref(v_traces_1419_);
v_sz_1421_ = lean_array_size(v___x_1420_);
v___x_1422_ = ((size_t)0ULL);
v___x_1423_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5(v_sz_1421_, v___x_1422_, v___x_1420_);
v_msg_1424_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_1424_, 0, v_data_1400_);
lean_ctor_set(v_msg_1424_, 1, v_msg_1402_);
lean_ctor_set(v_msg_1424_, 2, v___x_1423_);
v___x_1425_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1_spec__1(v_msg_1424_, v___y_1403_, v___y_1404_, v___x_1416_, v___y_1406_);
lean_dec_ref_known(v___x_1416_, 3);
v_a_1426_ = lean_ctor_get(v___x_1425_, 0);
v_isSharedCheck_1464_ = !lean_is_exclusive(v___x_1425_);
if (v_isSharedCheck_1464_ == 0)
{
v___x_1428_ = v___x_1425_;
v_isShared_1429_ = v_isSharedCheck_1464_;
goto v_resetjp_1427_;
}
else
{
lean_inc(v_a_1426_);
lean_dec(v___x_1425_);
v___x_1428_ = lean_box(0);
v_isShared_1429_ = v_isSharedCheck_1464_;
goto v_resetjp_1427_;
}
v_resetjp_1427_:
{
lean_object* v___x_1430_; lean_object* v_traceState_1431_; lean_object* v_env_1432_; lean_object* v_nextMacroScope_1433_; lean_object* v_ngen_1434_; lean_object* v_auxDeclNGen_1435_; lean_object* v_cache_1436_; lean_object* v_recordedDeps_1437_; lean_object* v_messages_1438_; lean_object* v_infoState_1439_; lean_object* v_snapshotTasks_1440_; lean_object* v___x_1442_; uint8_t v_isShared_1443_; uint8_t v_isSharedCheck_1463_; 
v___x_1430_ = lean_st_ref_take(v___y_1406_);
v_traceState_1431_ = lean_ctor_get(v___x_1430_, 4);
v_env_1432_ = lean_ctor_get(v___x_1430_, 0);
v_nextMacroScope_1433_ = lean_ctor_get(v___x_1430_, 1);
v_ngen_1434_ = lean_ctor_get(v___x_1430_, 2);
v_auxDeclNGen_1435_ = lean_ctor_get(v___x_1430_, 3);
v_cache_1436_ = lean_ctor_get(v___x_1430_, 5);
v_recordedDeps_1437_ = lean_ctor_get(v___x_1430_, 6);
v_messages_1438_ = lean_ctor_get(v___x_1430_, 7);
v_infoState_1439_ = lean_ctor_get(v___x_1430_, 8);
v_snapshotTasks_1440_ = lean_ctor_get(v___x_1430_, 9);
v_isSharedCheck_1463_ = !lean_is_exclusive(v___x_1430_);
if (v_isSharedCheck_1463_ == 0)
{
v___x_1442_ = v___x_1430_;
v_isShared_1443_ = v_isSharedCheck_1463_;
goto v_resetjp_1441_;
}
else
{
lean_inc(v_snapshotTasks_1440_);
lean_inc(v_infoState_1439_);
lean_inc(v_messages_1438_);
lean_inc(v_recordedDeps_1437_);
lean_inc(v_cache_1436_);
lean_inc(v_traceState_1431_);
lean_inc(v_auxDeclNGen_1435_);
lean_inc(v_ngen_1434_);
lean_inc(v_nextMacroScope_1433_);
lean_inc(v_env_1432_);
lean_dec(v___x_1430_);
v___x_1442_ = lean_box(0);
v_isShared_1443_ = v_isSharedCheck_1463_;
goto v_resetjp_1441_;
}
v_resetjp_1441_:
{
uint64_t v_tid_1444_; lean_object* v___x_1446_; uint8_t v_isShared_1447_; uint8_t v_isSharedCheck_1461_; 
v_tid_1444_ = lean_ctor_get_uint64(v_traceState_1431_, sizeof(void*)*1);
v_isSharedCheck_1461_ = !lean_is_exclusive(v_traceState_1431_);
if (v_isSharedCheck_1461_ == 0)
{
lean_object* v_unused_1462_; 
v_unused_1462_ = lean_ctor_get(v_traceState_1431_, 0);
lean_dec(v_unused_1462_);
v___x_1446_ = v_traceState_1431_;
v_isShared_1447_ = v_isSharedCheck_1461_;
goto v_resetjp_1445_;
}
else
{
lean_dec(v_traceState_1431_);
v___x_1446_ = lean_box(0);
v_isShared_1447_ = v_isSharedCheck_1461_;
goto v_resetjp_1445_;
}
v_resetjp_1445_:
{
lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1452_; 
v___x_1448_ = lean_box(0);
v___x_1449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1449_, 0, v_ref_1401_);
lean_ctor_set(v___x_1449_, 1, v_a_1426_);
v___x_1450_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_1399_, v___x_1449_);
if (v_isShared_1447_ == 0)
{
lean_ctor_set(v___x_1446_, 0, v___x_1450_);
v___x_1452_ = v___x_1446_;
goto v_reusejp_1451_;
}
else
{
lean_object* v_reuseFailAlloc_1460_; 
v_reuseFailAlloc_1460_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1460_, 0, v___x_1450_);
lean_ctor_set_uint64(v_reuseFailAlloc_1460_, sizeof(void*)*1, v_tid_1444_);
v___x_1452_ = v_reuseFailAlloc_1460_;
goto v_reusejp_1451_;
}
v_reusejp_1451_:
{
lean_object* v___x_1454_; 
if (v_isShared_1443_ == 0)
{
lean_ctor_set(v___x_1442_, 4, v___x_1452_);
v___x_1454_ = v___x_1442_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1459_; 
v_reuseFailAlloc_1459_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1459_, 0, v_env_1432_);
lean_ctor_set(v_reuseFailAlloc_1459_, 1, v_nextMacroScope_1433_);
lean_ctor_set(v_reuseFailAlloc_1459_, 2, v_ngen_1434_);
lean_ctor_set(v_reuseFailAlloc_1459_, 3, v_auxDeclNGen_1435_);
lean_ctor_set(v_reuseFailAlloc_1459_, 4, v___x_1452_);
lean_ctor_set(v_reuseFailAlloc_1459_, 5, v_cache_1436_);
lean_ctor_set(v_reuseFailAlloc_1459_, 6, v_recordedDeps_1437_);
lean_ctor_set(v_reuseFailAlloc_1459_, 7, v_messages_1438_);
lean_ctor_set(v_reuseFailAlloc_1459_, 8, v_infoState_1439_);
lean_ctor_set(v_reuseFailAlloc_1459_, 9, v_snapshotTasks_1440_);
v___x_1454_ = v_reuseFailAlloc_1459_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
lean_object* v___x_1455_; lean_object* v___x_1457_; 
v___x_1455_ = lean_st_ref_put(v___y_1406_, v___x_1454_);
if (v_isShared_1429_ == 0)
{
lean_ctor_set(v___x_1428_, 0, v___x_1448_);
v___x_1457_ = v___x_1428_;
goto v_reusejp_1456_;
}
else
{
lean_object* v_reuseFailAlloc_1458_; 
v_reuseFailAlloc_1458_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1458_, 0, v___x_1448_);
v___x_1457_ = v_reuseFailAlloc_1458_;
goto v_reusejp_1456_;
}
v_reusejp_1456_:
{
return v___x_1457_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg___boxed(lean_object* v_oldTraces_1465_, lean_object* v_data_1466_, lean_object* v_ref_1467_, lean_object* v_msg_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_){
_start:
{
lean_object* v_res_1474_; 
v_res_1474_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(v_oldTraces_1465_, v_data_1466_, v_ref_1467_, v_msg_1468_, v___y_1469_, v___y_1470_, v___y_1471_, v___y_1472_);
lean_dec(v___y_1472_);
lean_dec_ref(v___y_1471_);
lean_dec(v___y_1470_);
lean_dec_ref(v___y_1469_);
return v_res_1474_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1(void){
_start:
{
lean_object* v___x_1476_; lean_object* v___x_1477_; 
v___x_1476_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__0));
v___x_1477_ = l_Lean_stringToMessageData(v___x_1476_);
return v___x_1477_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__2(void){
_start:
{
lean_object* v___x_1478_; double v___x_1479_; 
v___x_1478_ = lean_unsigned_to_nat(1000u);
v___x_1479_ = lean_float_of_nat(v___x_1478_);
return v___x_1479_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(lean_object* v_cls_1480_, uint8_t v_collapsed_1481_, lean_object* v_tag_1482_, lean_object* v_opts_1483_, uint8_t v_clsEnabled_1484_, lean_object* v_oldTraces_1485_, lean_object* v_msg_1486_, lean_object* v_resStartStop_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_){
_start:
{
lean_object* v_fst_1500_; lean_object* v_snd_1501_; lean_object* v___y_1503_; lean_object* v___y_1504_; lean_object* v_data_1505_; lean_object* v_fst_1508_; lean_object* v_snd_1509_; lean_object* v___x_1510_; uint8_t v___x_1511_; lean_object* v___y_1513_; lean_object* v_a_1514_; uint8_t v___y_1529_; double v___y_1561_; 
v_fst_1500_ = lean_ctor_get(v_resStartStop_1487_, 0);
lean_inc(v_fst_1500_);
v_snd_1501_ = lean_ctor_get(v_resStartStop_1487_, 1);
lean_inc(v_snd_1501_);
lean_dec_ref(v_resStartStop_1487_);
v_fst_1508_ = lean_ctor_get(v_snd_1501_, 0);
lean_inc(v_fst_1508_);
v_snd_1509_ = lean_ctor_get(v_snd_1501_, 1);
lean_inc(v_snd_1509_);
lean_dec(v_snd_1501_);
v___x_1510_ = l_Lean_trace_profiler;
v___x_1511_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1483_, v___x_1510_);
if (v___x_1511_ == 0)
{
v___y_1529_ = v___x_1511_;
goto v___jp_1528_;
}
else
{
lean_object* v___x_1566_; uint8_t v___x_1567_; 
v___x_1566_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1567_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1483_, v___x_1566_);
if (v___x_1567_ == 0)
{
lean_object* v___x_1568_; lean_object* v___x_1569_; double v___x_1570_; double v___x_1571_; double v___x_1572_; 
v___x_1568_ = l_Lean_trace_profiler_threshold;
v___x_1569_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1483_, v___x_1568_);
v___x_1570_ = lean_float_of_nat(v___x_1569_);
v___x_1571_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__2, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__2_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__2);
v___x_1572_ = lean_float_div(v___x_1570_, v___x_1571_);
v___y_1561_ = v___x_1572_;
goto v___jp_1560_;
}
else
{
lean_object* v___x_1573_; lean_object* v___x_1574_; double v___x_1575_; 
v___x_1573_ = l_Lean_trace_profiler_threshold;
v___x_1574_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1483_, v___x_1573_);
v___x_1575_ = lean_float_of_nat(v___x_1574_);
v___y_1561_ = v___x_1575_;
goto v___jp_1560_;
}
}
v___jp_1502_:
{
lean_object* v___x_1506_; 
lean_inc(v___y_1503_);
v___x_1506_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(v_oldTraces_1485_, v_data_1505_, v___y_1503_, v___y_1504_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_);
if (lean_obj_tag(v___x_1506_) == 0)
{
lean_object* v___x_1507_; 
lean_dec_ref_known(v___x_1506_, 1);
v___x_1507_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_fst_1500_);
return v___x_1507_;
}
else
{
lean_dec(v_fst_1500_);
return v___x_1506_;
}
}
v___jp_1512_:
{
uint8_t v_result_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; double v___x_1518_; lean_object* v_data_1519_; 
v_result_1515_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6(v_fst_1500_);
v___x_1516_ = lean_box(v_result_1515_);
v___x_1517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1517_, 0, v___x_1516_);
v___x_1518_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0);
lean_inc_ref(v_tag_1482_);
lean_inc_ref(v___x_1517_);
lean_inc(v_cls_1480_);
v_data_1519_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1519_, 0, v_cls_1480_);
lean_ctor_set(v_data_1519_, 1, v___x_1517_);
lean_ctor_set(v_data_1519_, 2, v_tag_1482_);
lean_ctor_set_float(v_data_1519_, sizeof(void*)*3, v___x_1518_);
lean_ctor_set_float(v_data_1519_, sizeof(void*)*3 + 8, v___x_1518_);
lean_ctor_set_uint8(v_data_1519_, sizeof(void*)*3 + 16, v_collapsed_1481_);
if (v___x_1511_ == 0)
{
lean_dec_ref_known(v___x_1517_, 1);
lean_dec(v_snd_1509_);
lean_dec(v_fst_1508_);
lean_dec_ref(v_tag_1482_);
lean_dec(v_cls_1480_);
v___y_1503_ = v___y_1513_;
v___y_1504_ = v_a_1514_;
v_data_1505_ = v_data_1519_;
goto v___jp_1502_;
}
else
{
lean_object* v_data_1520_; double v___x_1521_; double v___x_1522_; 
lean_dec_ref_known(v_data_1519_, 3);
v_data_1520_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1520_, 0, v_cls_1480_);
lean_ctor_set(v_data_1520_, 1, v___x_1517_);
lean_ctor_set(v_data_1520_, 2, v_tag_1482_);
v___x_1521_ = lean_unbox_float(v_fst_1508_);
lean_dec(v_fst_1508_);
lean_ctor_set_float(v_data_1520_, sizeof(void*)*3, v___x_1521_);
v___x_1522_ = lean_unbox_float(v_snd_1509_);
lean_dec(v_snd_1509_);
lean_ctor_set_float(v_data_1520_, sizeof(void*)*3 + 8, v___x_1522_);
lean_ctor_set_uint8(v_data_1520_, sizeof(void*)*3 + 16, v_collapsed_1481_);
v___y_1503_ = v___y_1513_;
v___y_1504_ = v_a_1514_;
v_data_1505_ = v_data_1520_;
goto v___jp_1502_;
}
}
v___jp_1523_:
{
lean_object* v_ref_1524_; lean_object* v___x_1525_; 
v_ref_1524_ = lean_ctor_get(v___y_1497_, 2);
lean_inc(v___y_1498_);
lean_inc_ref(v___y_1497_);
lean_inc(v___y_1496_);
lean_inc_ref(v___y_1495_);
lean_inc(v___y_1494_);
lean_inc_ref(v___y_1493_);
lean_inc(v___y_1492_);
lean_inc_ref(v___y_1491_);
lean_inc(v___y_1490_);
lean_inc(v___y_1489_);
lean_inc_ref(v___y_1488_);
lean_inc(v_fst_1500_);
v___x_1525_ = lean_apply_13(v_msg_1486_, v_fst_1500_, v___y_1488_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, lean_box(0));
if (lean_obj_tag(v___x_1525_) == 0)
{
lean_object* v_a_1526_; 
v_a_1526_ = lean_ctor_get(v___x_1525_, 0);
lean_inc(v_a_1526_);
lean_dec_ref_known(v___x_1525_, 1);
v___y_1513_ = v_ref_1524_;
v_a_1514_ = v_a_1526_;
goto v___jp_1512_;
}
else
{
lean_object* v___x_1527_; 
lean_dec_ref_known(v___x_1525_, 1);
v___x_1527_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1);
v___y_1513_ = v_ref_1524_;
v_a_1514_ = v___x_1527_;
goto v___jp_1512_;
}
}
v___jp_1528_:
{
if (v_clsEnabled_1484_ == 0)
{
if (v___y_1529_ == 0)
{
lean_object* v___x_1530_; lean_object* v_traceState_1531_; lean_object* v_env_1532_; lean_object* v_nextMacroScope_1533_; lean_object* v_ngen_1534_; lean_object* v_auxDeclNGen_1535_; lean_object* v_cache_1536_; lean_object* v_recordedDeps_1537_; lean_object* v_messages_1538_; lean_object* v_infoState_1539_; lean_object* v_snapshotTasks_1540_; lean_object* v___x_1542_; uint8_t v_isShared_1543_; uint8_t v_isSharedCheck_1559_; 
lean_dec(v_snd_1509_);
lean_dec(v_fst_1508_);
lean_dec_ref(v_msg_1486_);
lean_dec_ref(v_tag_1482_);
lean_dec(v_cls_1480_);
v___x_1530_ = lean_st_ref_take(v___y_1498_);
v_traceState_1531_ = lean_ctor_get(v___x_1530_, 4);
v_env_1532_ = lean_ctor_get(v___x_1530_, 0);
v_nextMacroScope_1533_ = lean_ctor_get(v___x_1530_, 1);
v_ngen_1534_ = lean_ctor_get(v___x_1530_, 2);
v_auxDeclNGen_1535_ = lean_ctor_get(v___x_1530_, 3);
v_cache_1536_ = lean_ctor_get(v___x_1530_, 5);
v_recordedDeps_1537_ = lean_ctor_get(v___x_1530_, 6);
v_messages_1538_ = lean_ctor_get(v___x_1530_, 7);
v_infoState_1539_ = lean_ctor_get(v___x_1530_, 8);
v_snapshotTasks_1540_ = lean_ctor_get(v___x_1530_, 9);
v_isSharedCheck_1559_ = !lean_is_exclusive(v___x_1530_);
if (v_isSharedCheck_1559_ == 0)
{
v___x_1542_ = v___x_1530_;
v_isShared_1543_ = v_isSharedCheck_1559_;
goto v_resetjp_1541_;
}
else
{
lean_inc(v_snapshotTasks_1540_);
lean_inc(v_infoState_1539_);
lean_inc(v_messages_1538_);
lean_inc(v_recordedDeps_1537_);
lean_inc(v_cache_1536_);
lean_inc(v_traceState_1531_);
lean_inc(v_auxDeclNGen_1535_);
lean_inc(v_ngen_1534_);
lean_inc(v_nextMacroScope_1533_);
lean_inc(v_env_1532_);
lean_dec(v___x_1530_);
v___x_1542_ = lean_box(0);
v_isShared_1543_ = v_isSharedCheck_1559_;
goto v_resetjp_1541_;
}
v_resetjp_1541_:
{
uint64_t v_tid_1544_; lean_object* v_traces_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1558_; 
v_tid_1544_ = lean_ctor_get_uint64(v_traceState_1531_, sizeof(void*)*1);
v_traces_1545_ = lean_ctor_get(v_traceState_1531_, 0);
v_isSharedCheck_1558_ = !lean_is_exclusive(v_traceState_1531_);
if (v_isSharedCheck_1558_ == 0)
{
v___x_1547_ = v_traceState_1531_;
v_isShared_1548_ = v_isSharedCheck_1558_;
goto v_resetjp_1546_;
}
else
{
lean_inc(v_traces_1545_);
lean_dec(v_traceState_1531_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1558_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
lean_object* v___x_1549_; lean_object* v___x_1551_; 
v___x_1549_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1485_, v_traces_1545_);
lean_dec_ref(v_traces_1545_);
if (v_isShared_1548_ == 0)
{
lean_ctor_set(v___x_1547_, 0, v___x_1549_);
v___x_1551_ = v___x_1547_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1557_; 
v_reuseFailAlloc_1557_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1557_, 0, v___x_1549_);
lean_ctor_set_uint64(v_reuseFailAlloc_1557_, sizeof(void*)*1, v_tid_1544_);
v___x_1551_ = v_reuseFailAlloc_1557_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
lean_object* v___x_1553_; 
if (v_isShared_1543_ == 0)
{
lean_ctor_set(v___x_1542_, 4, v___x_1551_);
v___x_1553_ = v___x_1542_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1556_; 
v_reuseFailAlloc_1556_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1556_, 0, v_env_1532_);
lean_ctor_set(v_reuseFailAlloc_1556_, 1, v_nextMacroScope_1533_);
lean_ctor_set(v_reuseFailAlloc_1556_, 2, v_ngen_1534_);
lean_ctor_set(v_reuseFailAlloc_1556_, 3, v_auxDeclNGen_1535_);
lean_ctor_set(v_reuseFailAlloc_1556_, 4, v___x_1551_);
lean_ctor_set(v_reuseFailAlloc_1556_, 5, v_cache_1536_);
lean_ctor_set(v_reuseFailAlloc_1556_, 6, v_recordedDeps_1537_);
lean_ctor_set(v_reuseFailAlloc_1556_, 7, v_messages_1538_);
lean_ctor_set(v_reuseFailAlloc_1556_, 8, v_infoState_1539_);
lean_ctor_set(v_reuseFailAlloc_1556_, 9, v_snapshotTasks_1540_);
v___x_1553_ = v_reuseFailAlloc_1556_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
lean_object* v___x_1554_; lean_object* v___x_1555_; 
v___x_1554_ = lean_st_ref_put(v___y_1498_, v___x_1553_);
v___x_1555_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_fst_1500_);
return v___x_1555_;
}
}
}
}
}
else
{
goto v___jp_1523_;
}
}
else
{
goto v___jp_1523_;
}
}
v___jp_1560_:
{
double v___x_1562_; double v___x_1563_; double v___x_1564_; uint8_t v___x_1565_; 
v___x_1562_ = lean_unbox_float(v_snd_1509_);
v___x_1563_ = lean_unbox_float(v_fst_1508_);
v___x_1564_ = lean_float_sub(v___x_1562_, v___x_1563_);
v___x_1565_ = lean_float_decLt(v___y_1561_, v___x_1564_);
v___y_1529_ = v___x_1565_;
goto v___jp_1528_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___boxed(lean_object** _args){
lean_object* v_cls_1576_ = _args[0];
lean_object* v_collapsed_1577_ = _args[1];
lean_object* v_tag_1578_ = _args[2];
lean_object* v_opts_1579_ = _args[3];
lean_object* v_clsEnabled_1580_ = _args[4];
lean_object* v_oldTraces_1581_ = _args[5];
lean_object* v_msg_1582_ = _args[6];
lean_object* v_resStartStop_1583_ = _args[7];
lean_object* v___y_1584_ = _args[8];
lean_object* v___y_1585_ = _args[9];
lean_object* v___y_1586_ = _args[10];
lean_object* v___y_1587_ = _args[11];
lean_object* v___y_1588_ = _args[12];
lean_object* v___y_1589_ = _args[13];
lean_object* v___y_1590_ = _args[14];
lean_object* v___y_1591_ = _args[15];
lean_object* v___y_1592_ = _args[16];
lean_object* v___y_1593_ = _args[17];
lean_object* v___y_1594_ = _args[18];
lean_object* v___y_1595_ = _args[19];
_start:
{
uint8_t v_collapsed_boxed_1596_; uint8_t v_clsEnabled_boxed_1597_; lean_object* v_res_1598_; 
v_collapsed_boxed_1596_ = lean_unbox(v_collapsed_1577_);
v_clsEnabled_boxed_1597_ = lean_unbox(v_clsEnabled_1580_);
v_res_1598_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(v_cls_1576_, v_collapsed_boxed_1596_, v_tag_1578_, v_opts_1579_, v_clsEnabled_boxed_1597_, v_oldTraces_1581_, v_msg_1582_, v_resStartStop_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_);
lean_dec(v___y_1594_);
lean_dec_ref(v___y_1593_);
lean_dec(v___y_1592_);
lean_dec_ref(v___y_1591_);
lean_dec(v___y_1590_);
lean_dec_ref(v___y_1589_);
lean_dec(v___y_1588_);
lean_dec_ref(v___y_1587_);
lean_dec(v___y_1586_);
lean_dec(v___y_1585_);
lean_dec_ref(v___y_1584_);
lean_dec_ref(v_opts_1579_);
return v_res_1598_;
}
}
static double _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1(void){
_start:
{
lean_object* v___x_1600_; double v___x_1601_; 
v___x_1600_ = lean_unsigned_to_nat(1000000000u);
v___x_1601_ = lean_float_of_nat(v___x_1600_);
return v___x_1601_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers(lean_object* v_a_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_, lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_){
_start:
{
lean_object* v___f_1616_; lean_object* v___x_1617_; lean_object* v_eprBvProblem_1618_; lean_object* v_sortInfo_1619_; lean_object* v_sortMap_1620_; lean_object* v_predInfo_1621_; lean_object* v_groundFacts_1622_; lean_object* v_quantifiedFacts_1623_; lean_object* v___x_1625_; uint8_t v_isShared_1626_; uint8_t v_isSharedCheck_1774_; 
v___f_1616_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__0));
v___x_1617_ = lean_st_ref_get(v_a_1605_);
v_eprBvProblem_1618_ = lean_ctor_get(v___x_1617_, 4);
lean_inc_ref(v_eprBvProblem_1618_);
lean_dec(v___x_1617_);
v_sortInfo_1619_ = lean_ctor_get(v_eprBvProblem_1618_, 0);
v_sortMap_1620_ = lean_ctor_get(v_eprBvProblem_1618_, 1);
v_predInfo_1621_ = lean_ctor_get(v_eprBvProblem_1618_, 2);
v_groundFacts_1622_ = lean_ctor_get(v_eprBvProblem_1618_, 3);
v_quantifiedFacts_1623_ = lean_ctor_get(v_eprBvProblem_1618_, 4);
v_isSharedCheck_1774_ = !lean_is_exclusive(v_eprBvProblem_1618_);
if (v_isSharedCheck_1774_ == 0)
{
v___x_1625_ = v_eprBvProblem_1618_;
v_isShared_1626_ = v_isSharedCheck_1774_;
goto v_resetjp_1624_;
}
else
{
lean_inc(v_quantifiedFacts_1623_);
lean_inc(v_groundFacts_1622_);
lean_inc(v_predInfo_1621_);
lean_inc(v_sortMap_1620_);
lean_inc(v_sortInfo_1619_);
lean_dec(v_eprBvProblem_1618_);
v___x_1625_ = lean_box(0);
v_isShared_1626_ = v_isSharedCheck_1774_;
goto v_resetjp_1624_;
}
v_resetjp_1624_:
{
lean_object* v_facts_1628_; lean_object* v___y_1629_; lean_object* v___x_1650_; lean_object* v___x_1651_; uint8_t v___x_1652_; 
v___x_1650_ = lean_array_get_size(v_quantifiedFacts_1623_);
v___x_1651_ = lean_unsigned_to_nat(0u);
v___x_1652_ = lean_nat_dec_eq(v___x_1650_, v___x_1651_);
if (v___x_1652_ == 0)
{
lean_object* v_toCold_1653_; lean_object* v_options_1654_; lean_object* v_inheritedTraceOptions_1655_; uint8_t v_hasTrace_1656_; lean_object* v___f_1657_; 
v_toCold_1653_ = lean_ctor_get(v_a_1613_, 0);
v_options_1654_ = lean_ctor_get(v_toCold_1653_, 2);
v_inheritedTraceOptions_1655_ = lean_ctor_get(v_toCold_1653_, 11);
v_hasTrace_1656_ = lean_ctor_get_uint8(v_options_1654_, sizeof(void*)*1);
v___f_1657_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1___boxed), 17, 1);
lean_closure_set(v___f_1657_, 0, v_quantifiedFacts_1623_);
if (v_hasTrace_1656_ == 0)
{
lean_object* v___x_1658_; 
v___x_1658_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v___f_1657_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_);
if (lean_obj_tag(v___x_1658_) == 0)
{
lean_object* v_a_1659_; 
v_a_1659_ = lean_ctor_get(v___x_1658_, 0);
lean_inc(v_a_1659_);
lean_dec_ref_known(v___x_1658_, 1);
v_facts_1628_ = v_a_1659_;
v___y_1629_ = v_a_1605_;
goto v___jp_1627_;
}
else
{
lean_object* v_a_1660_; lean_object* v___x_1662_; uint8_t v_isShared_1663_; uint8_t v_isSharedCheck_1667_; 
lean_del_object(v___x_1625_);
lean_dec_ref(v_groundFacts_1622_);
lean_dec_ref(v_predInfo_1621_);
lean_dec_ref(v_sortMap_1620_);
lean_dec_ref(v_sortInfo_1619_);
v_a_1660_ = lean_ctor_get(v___x_1658_, 0);
v_isSharedCheck_1667_ = !lean_is_exclusive(v___x_1658_);
if (v_isSharedCheck_1667_ == 0)
{
v___x_1662_ = v___x_1658_;
v_isShared_1663_ = v_isSharedCheck_1667_;
goto v_resetjp_1661_;
}
else
{
lean_inc(v_a_1660_);
lean_dec(v___x_1658_);
v___x_1662_ = lean_box(0);
v_isShared_1663_ = v_isSharedCheck_1667_;
goto v_resetjp_1661_;
}
v_resetjp_1661_:
{
lean_object* v___x_1665_; 
if (v_isShared_1663_ == 0)
{
v___x_1665_ = v___x_1662_;
goto v_reusejp_1664_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v_a_1660_);
v___x_1665_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1664_;
}
v_reusejp_1664_:
{
return v___x_1665_;
}
}
}
}
else
{
lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; uint8_t v___x_1671_; lean_object* v___y_1673_; lean_object* v___y_1674_; lean_object* v_a_1675_; lean_object* v___y_1688_; lean_object* v___y_1689_; lean_object* v_a_1690_; 
v___x_1668_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8));
v___x_1669_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_1670_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11);
v___x_1671_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1655_, v_options_1654_, v___x_1670_);
if (v___x_1671_ == 0)
{
lean_object* v___x_1760_; uint8_t v___x_1761_; 
v___x_1760_ = l_Lean_trace_profiler;
v___x_1761_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_1654_, v___x_1760_);
if (v___x_1761_ == 0)
{
lean_object* v___x_1762_; 
v___x_1762_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v___f_1657_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_);
if (lean_obj_tag(v___x_1762_) == 0)
{
lean_object* v_a_1763_; 
v_a_1763_ = lean_ctor_get(v___x_1762_, 0);
lean_inc(v_a_1763_);
lean_dec_ref_known(v___x_1762_, 1);
v_facts_1628_ = v_a_1763_;
v___y_1629_ = v_a_1605_;
goto v___jp_1627_;
}
else
{
lean_object* v_a_1764_; lean_object* v___x_1766_; uint8_t v_isShared_1767_; uint8_t v_isSharedCheck_1771_; 
lean_del_object(v___x_1625_);
lean_dec_ref(v_groundFacts_1622_);
lean_dec_ref(v_predInfo_1621_);
lean_dec_ref(v_sortMap_1620_);
lean_dec_ref(v_sortInfo_1619_);
v_a_1764_ = lean_ctor_get(v___x_1762_, 0);
v_isSharedCheck_1771_ = !lean_is_exclusive(v___x_1762_);
if (v_isSharedCheck_1771_ == 0)
{
v___x_1766_ = v___x_1762_;
v_isShared_1767_ = v_isSharedCheck_1771_;
goto v_resetjp_1765_;
}
else
{
lean_inc(v_a_1764_);
lean_dec(v___x_1762_);
v___x_1766_ = lean_box(0);
v_isShared_1767_ = v_isSharedCheck_1771_;
goto v_resetjp_1765_;
}
v_resetjp_1765_:
{
lean_object* v___x_1769_; 
if (v_isShared_1767_ == 0)
{
v___x_1769_ = v___x_1766_;
goto v_reusejp_1768_;
}
else
{
lean_object* v_reuseFailAlloc_1770_; 
v_reuseFailAlloc_1770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1770_, 0, v_a_1764_);
v___x_1769_ = v_reuseFailAlloc_1770_;
goto v_reusejp_1768_;
}
v_reusejp_1768_:
{
return v___x_1769_;
}
}
}
}
else
{
lean_del_object(v___x_1625_);
goto v___jp_1699_;
}
}
else
{
lean_del_object(v___x_1625_);
goto v___jp_1699_;
}
v___jp_1672_:
{
lean_object* v___x_1676_; double v___x_1677_; double v___x_1678_; double v___x_1679_; double v___x_1680_; double v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; 
v___x_1676_ = lean_io_mono_nanos_now();
v___x_1677_ = lean_float_of_nat(v___y_1673_);
v___x_1678_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_1679_ = lean_float_div(v___x_1677_, v___x_1678_);
v___x_1680_ = lean_float_of_nat(v___x_1676_);
v___x_1681_ = lean_float_div(v___x_1680_, v___x_1678_);
v___x_1682_ = lean_box_float(v___x_1679_);
v___x_1683_ = lean_box_float(v___x_1681_);
v___x_1684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1684_, 0, v___x_1682_);
lean_ctor_set(v___x_1684_, 1, v___x_1683_);
v___x_1685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1685_, 0, v_a_1675_);
lean_ctor_set(v___x_1685_, 1, v___x_1684_);
v___x_1686_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(v___x_1668_, v_hasTrace_1656_, v___x_1669_, v_options_1654_, v___x_1671_, v___y_1674_, v___f_1616_, v___x_1685_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_);
return v___x_1686_;
}
v___jp_1687_:
{
lean_object* v___x_1691_; double v___x_1692_; double v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; 
v___x_1691_ = lean_io_get_num_heartbeats();
v___x_1692_ = lean_float_of_nat(v___y_1689_);
v___x_1693_ = lean_float_of_nat(v___x_1691_);
v___x_1694_ = lean_box_float(v___x_1692_);
v___x_1695_ = lean_box_float(v___x_1693_);
v___x_1696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1696_, 0, v___x_1694_);
lean_ctor_set(v___x_1696_, 1, v___x_1695_);
v___x_1697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1697_, 0, v_a_1690_);
lean_ctor_set(v___x_1697_, 1, v___x_1696_);
v___x_1698_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(v___x_1668_, v_hasTrace_1656_, v___x_1669_, v_options_1654_, v___x_1671_, v___y_1688_, v___f_1616_, v___x_1697_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_);
return v___x_1698_;
}
v___jp_1699_:
{
lean_object* v___x_1700_; lean_object* v_a_1701_; lean_object* v___x_1702_; uint8_t v___x_1703_; 
v___x_1700_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v_a_1614_);
v_a_1701_ = lean_ctor_get(v___x_1700_, 0);
lean_inc(v_a_1701_);
lean_dec_ref(v___x_1700_);
v___x_1702_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1703_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_1654_, v___x_1702_);
if (v___x_1703_ == 0)
{
lean_object* v___x_1704_; lean_object* v___x_1705_; 
v___x_1704_ = lean_io_mono_nanos_now();
v___x_1705_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v___f_1657_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_);
if (lean_obj_tag(v___x_1705_) == 0)
{
lean_object* v_a_1706_; lean_object* v___x_1707_; lean_object* v_caches_1708_; lean_object* v_typeAnalysis_1709_; lean_object* v_target_1710_; lean_object* v_hypotheses_1711_; uint8_t v_didChange_1712_; lean_object* v___x_1714_; uint8_t v_isShared_1715_; uint8_t v_isSharedCheck_1722_; 
v_a_1706_ = lean_ctor_get(v___x_1705_, 0);
lean_inc(v_a_1706_);
lean_dec_ref_known(v___x_1705_, 1);
v___x_1707_ = lean_st_ref_take(v_a_1605_);
v_caches_1708_ = lean_ctor_get(v___x_1707_, 0);
v_typeAnalysis_1709_ = lean_ctor_get(v___x_1707_, 1);
v_target_1710_ = lean_ctor_get(v___x_1707_, 2);
v_hypotheses_1711_ = lean_ctor_get(v___x_1707_, 3);
v_didChange_1712_ = lean_ctor_get_uint8(v___x_1707_, sizeof(void*)*5);
v_isSharedCheck_1722_ = !lean_is_exclusive(v___x_1707_);
if (v_isSharedCheck_1722_ == 0)
{
lean_object* v_unused_1723_; 
v_unused_1723_ = lean_ctor_get(v___x_1707_, 4);
lean_dec(v_unused_1723_);
v___x_1714_ = v___x_1707_;
v_isShared_1715_ = v_isSharedCheck_1722_;
goto v_resetjp_1713_;
}
else
{
lean_inc(v_hypotheses_1711_);
lean_inc(v_target_1710_);
lean_inc(v_typeAnalysis_1709_);
lean_inc(v_caches_1708_);
lean_dec(v___x_1707_);
v___x_1714_ = lean_box(0);
v_isShared_1715_ = v_isSharedCheck_1722_;
goto v_resetjp_1713_;
}
v_resetjp_1713_:
{
lean_object* v___x_1716_; lean_object* v___x_1718_; 
v___x_1716_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1716_, 0, v_sortInfo_1619_);
lean_ctor_set(v___x_1716_, 1, v_sortMap_1620_);
lean_ctor_set(v___x_1716_, 2, v_predInfo_1621_);
lean_ctor_set(v___x_1716_, 3, v_groundFacts_1622_);
lean_ctor_set(v___x_1716_, 4, v_a_1706_);
if (v_isShared_1715_ == 0)
{
lean_ctor_set(v___x_1714_, 4, v___x_1716_);
v___x_1718_ = v___x_1714_;
goto v_reusejp_1717_;
}
else
{
lean_object* v_reuseFailAlloc_1721_; 
v_reuseFailAlloc_1721_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1721_, 0, v_caches_1708_);
lean_ctor_set(v_reuseFailAlloc_1721_, 1, v_typeAnalysis_1709_);
lean_ctor_set(v_reuseFailAlloc_1721_, 2, v_target_1710_);
lean_ctor_set(v_reuseFailAlloc_1721_, 3, v_hypotheses_1711_);
lean_ctor_set(v_reuseFailAlloc_1721_, 4, v___x_1716_);
lean_ctor_set_uint8(v_reuseFailAlloc_1721_, sizeof(void*)*5, v_didChange_1712_);
v___x_1718_ = v_reuseFailAlloc_1721_;
goto v_reusejp_1717_;
}
v_reusejp_1717_:
{
lean_object* v___x_1719_; lean_object* v___x_1720_; 
v___x_1719_ = lean_st_ref_put(v_a_1605_, v___x_1718_);
v___x_1720_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__2));
v___y_1673_ = v___x_1704_;
v___y_1674_ = v_a_1701_;
v_a_1675_ = v___x_1720_;
goto v___jp_1672_;
}
}
}
else
{
lean_object* v_a_1724_; lean_object* v___x_1726_; uint8_t v_isShared_1727_; uint8_t v_isSharedCheck_1731_; 
lean_dec_ref(v_groundFacts_1622_);
lean_dec_ref(v_predInfo_1621_);
lean_dec_ref(v_sortMap_1620_);
lean_dec_ref(v_sortInfo_1619_);
v_a_1724_ = lean_ctor_get(v___x_1705_, 0);
v_isSharedCheck_1731_ = !lean_is_exclusive(v___x_1705_);
if (v_isSharedCheck_1731_ == 0)
{
v___x_1726_ = v___x_1705_;
v_isShared_1727_ = v_isSharedCheck_1731_;
goto v_resetjp_1725_;
}
else
{
lean_inc(v_a_1724_);
lean_dec(v___x_1705_);
v___x_1726_ = lean_box(0);
v_isShared_1727_ = v_isSharedCheck_1731_;
goto v_resetjp_1725_;
}
v_resetjp_1725_:
{
lean_object* v___x_1729_; 
if (v_isShared_1727_ == 0)
{
lean_ctor_set_tag(v___x_1726_, 0);
v___x_1729_ = v___x_1726_;
goto v_reusejp_1728_;
}
else
{
lean_object* v_reuseFailAlloc_1730_; 
v_reuseFailAlloc_1730_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1730_, 0, v_a_1724_);
v___x_1729_ = v_reuseFailAlloc_1730_;
goto v_reusejp_1728_;
}
v_reusejp_1728_:
{
v___y_1673_ = v___x_1704_;
v___y_1674_ = v_a_1701_;
v_a_1675_ = v___x_1729_;
goto v___jp_1672_;
}
}
}
}
else
{
lean_object* v___x_1732_; lean_object* v___x_1733_; 
v___x_1732_ = lean_io_get_num_heartbeats();
v___x_1733_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v___f_1657_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_);
if (lean_obj_tag(v___x_1733_) == 0)
{
lean_object* v_a_1734_; lean_object* v___x_1735_; lean_object* v_caches_1736_; lean_object* v_typeAnalysis_1737_; lean_object* v_target_1738_; lean_object* v_hypotheses_1739_; uint8_t v_didChange_1740_; lean_object* v___x_1742_; uint8_t v_isShared_1743_; uint8_t v_isSharedCheck_1750_; 
v_a_1734_ = lean_ctor_get(v___x_1733_, 0);
lean_inc(v_a_1734_);
lean_dec_ref_known(v___x_1733_, 1);
v___x_1735_ = lean_st_ref_take(v_a_1605_);
v_caches_1736_ = lean_ctor_get(v___x_1735_, 0);
v_typeAnalysis_1737_ = lean_ctor_get(v___x_1735_, 1);
v_target_1738_ = lean_ctor_get(v___x_1735_, 2);
v_hypotheses_1739_ = lean_ctor_get(v___x_1735_, 3);
v_didChange_1740_ = lean_ctor_get_uint8(v___x_1735_, sizeof(void*)*5);
v_isSharedCheck_1750_ = !lean_is_exclusive(v___x_1735_);
if (v_isSharedCheck_1750_ == 0)
{
lean_object* v_unused_1751_; 
v_unused_1751_ = lean_ctor_get(v___x_1735_, 4);
lean_dec(v_unused_1751_);
v___x_1742_ = v___x_1735_;
v_isShared_1743_ = v_isSharedCheck_1750_;
goto v_resetjp_1741_;
}
else
{
lean_inc(v_hypotheses_1739_);
lean_inc(v_target_1738_);
lean_inc(v_typeAnalysis_1737_);
lean_inc(v_caches_1736_);
lean_dec(v___x_1735_);
v___x_1742_ = lean_box(0);
v_isShared_1743_ = v_isSharedCheck_1750_;
goto v_resetjp_1741_;
}
v_resetjp_1741_:
{
lean_object* v___x_1744_; lean_object* v___x_1746_; 
v___x_1744_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1744_, 0, v_sortInfo_1619_);
lean_ctor_set(v___x_1744_, 1, v_sortMap_1620_);
lean_ctor_set(v___x_1744_, 2, v_predInfo_1621_);
lean_ctor_set(v___x_1744_, 3, v_groundFacts_1622_);
lean_ctor_set(v___x_1744_, 4, v_a_1734_);
if (v_isShared_1743_ == 0)
{
lean_ctor_set(v___x_1742_, 4, v___x_1744_);
v___x_1746_ = v___x_1742_;
goto v_reusejp_1745_;
}
else
{
lean_object* v_reuseFailAlloc_1749_; 
v_reuseFailAlloc_1749_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1749_, 0, v_caches_1736_);
lean_ctor_set(v_reuseFailAlloc_1749_, 1, v_typeAnalysis_1737_);
lean_ctor_set(v_reuseFailAlloc_1749_, 2, v_target_1738_);
lean_ctor_set(v_reuseFailAlloc_1749_, 3, v_hypotheses_1739_);
lean_ctor_set(v_reuseFailAlloc_1749_, 4, v___x_1744_);
lean_ctor_set_uint8(v_reuseFailAlloc_1749_, sizeof(void*)*5, v_didChange_1740_);
v___x_1746_ = v_reuseFailAlloc_1749_;
goto v_reusejp_1745_;
}
v_reusejp_1745_:
{
lean_object* v___x_1747_; lean_object* v___x_1748_; 
v___x_1747_ = lean_st_ref_put(v_a_1605_, v___x_1746_);
v___x_1748_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__2));
v___y_1688_ = v_a_1701_;
v___y_1689_ = v___x_1732_;
v_a_1690_ = v___x_1748_;
goto v___jp_1687_;
}
}
}
else
{
lean_object* v_a_1752_; lean_object* v___x_1754_; uint8_t v_isShared_1755_; uint8_t v_isSharedCheck_1759_; 
lean_dec_ref(v_groundFacts_1622_);
lean_dec_ref(v_predInfo_1621_);
lean_dec_ref(v_sortMap_1620_);
lean_dec_ref(v_sortInfo_1619_);
v_a_1752_ = lean_ctor_get(v___x_1733_, 0);
v_isSharedCheck_1759_ = !lean_is_exclusive(v___x_1733_);
if (v_isSharedCheck_1759_ == 0)
{
v___x_1754_ = v___x_1733_;
v_isShared_1755_ = v_isSharedCheck_1759_;
goto v_resetjp_1753_;
}
else
{
lean_inc(v_a_1752_);
lean_dec(v___x_1733_);
v___x_1754_ = lean_box(0);
v_isShared_1755_ = v_isSharedCheck_1759_;
goto v_resetjp_1753_;
}
v_resetjp_1753_:
{
lean_object* v___x_1757_; 
if (v_isShared_1755_ == 0)
{
lean_ctor_set_tag(v___x_1754_, 0);
v___x_1757_ = v___x_1754_;
goto v_reusejp_1756_;
}
else
{
lean_object* v_reuseFailAlloc_1758_; 
v_reuseFailAlloc_1758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1758_, 0, v_a_1752_);
v___x_1757_ = v_reuseFailAlloc_1758_;
goto v_reusejp_1756_;
}
v_reusejp_1756_:
{
v___y_1688_ = v_a_1701_;
v___y_1689_ = v___x_1732_;
v_a_1690_ = v___x_1757_;
goto v___jp_1687_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1772_; lean_object* v___x_1773_; 
lean_del_object(v___x_1625_);
lean_dec_ref(v_quantifiedFacts_1623_);
lean_dec_ref(v_groundFacts_1622_);
lean_dec_ref(v_predInfo_1621_);
lean_dec_ref(v_sortMap_1620_);
lean_dec_ref(v_sortInfo_1619_);
v___x_1772_ = lean_box(0);
v___x_1773_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1773_, 0, v___x_1772_);
return v___x_1773_;
}
v___jp_1627_:
{
lean_object* v___x_1630_; lean_object* v_caches_1631_; lean_object* v_typeAnalysis_1632_; lean_object* v_target_1633_; lean_object* v_hypotheses_1634_; uint8_t v_didChange_1635_; lean_object* v___x_1637_; uint8_t v_isShared_1638_; uint8_t v_isSharedCheck_1648_; 
v___x_1630_ = lean_st_ref_take(v___y_1629_);
v_caches_1631_ = lean_ctor_get(v___x_1630_, 0);
v_typeAnalysis_1632_ = lean_ctor_get(v___x_1630_, 1);
v_target_1633_ = lean_ctor_get(v___x_1630_, 2);
v_hypotheses_1634_ = lean_ctor_get(v___x_1630_, 3);
v_didChange_1635_ = lean_ctor_get_uint8(v___x_1630_, sizeof(void*)*5);
v_isSharedCheck_1648_ = !lean_is_exclusive(v___x_1630_);
if (v_isSharedCheck_1648_ == 0)
{
lean_object* v_unused_1649_; 
v_unused_1649_ = lean_ctor_get(v___x_1630_, 4);
lean_dec(v_unused_1649_);
v___x_1637_ = v___x_1630_;
v_isShared_1638_ = v_isSharedCheck_1648_;
goto v_resetjp_1636_;
}
else
{
lean_inc(v_hypotheses_1634_);
lean_inc(v_target_1633_);
lean_inc(v_typeAnalysis_1632_);
lean_inc(v_caches_1631_);
lean_dec(v___x_1630_);
v___x_1637_ = lean_box(0);
v_isShared_1638_ = v_isSharedCheck_1648_;
goto v_resetjp_1636_;
}
v_resetjp_1636_:
{
lean_object* v___x_1639_; lean_object* v___x_1641_; 
v___x_1639_ = lean_box(0);
if (v_isShared_1626_ == 0)
{
lean_ctor_set(v___x_1625_, 4, v_facts_1628_);
v___x_1641_ = v___x_1625_;
goto v_reusejp_1640_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v_sortInfo_1619_);
lean_ctor_set(v_reuseFailAlloc_1647_, 1, v_sortMap_1620_);
lean_ctor_set(v_reuseFailAlloc_1647_, 2, v_predInfo_1621_);
lean_ctor_set(v_reuseFailAlloc_1647_, 3, v_groundFacts_1622_);
lean_ctor_set(v_reuseFailAlloc_1647_, 4, v_facts_1628_);
v___x_1641_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1640_;
}
v_reusejp_1640_:
{
lean_object* v___x_1643_; 
if (v_isShared_1638_ == 0)
{
lean_ctor_set(v___x_1637_, 4, v___x_1641_);
v___x_1643_ = v___x_1637_;
goto v_reusejp_1642_;
}
else
{
lean_object* v_reuseFailAlloc_1646_; 
v_reuseFailAlloc_1646_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1646_, 0, v_caches_1631_);
lean_ctor_set(v_reuseFailAlloc_1646_, 1, v_typeAnalysis_1632_);
lean_ctor_set(v_reuseFailAlloc_1646_, 2, v_target_1633_);
lean_ctor_set(v_reuseFailAlloc_1646_, 3, v_hypotheses_1634_);
lean_ctor_set(v_reuseFailAlloc_1646_, 4, v___x_1641_);
lean_ctor_set_uint8(v_reuseFailAlloc_1646_, sizeof(void*)*5, v_didChange_1635_);
v___x_1643_ = v_reuseFailAlloc_1646_;
goto v_reusejp_1642_;
}
v_reusejp_1642_:
{
lean_object* v___x_1644_; lean_object* v___x_1645_; 
v___x_1644_ = lean_st_ref_put(v___y_1629_, v___x_1643_);
v___x_1645_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1645_, 0, v___x_1639_);
return v___x_1645_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___boxed(lean_object* v_a_1775_, lean_object* v_a_1776_, lean_object* v_a_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_, lean_object* v_a_1780_, lean_object* v_a_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_){
_start:
{
lean_object* v_res_1787_; 
v_res_1787_ = l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers(v_a_1775_, v_a_1776_, v_a_1777_, v_a_1778_, v_a_1779_, v_a_1780_, v_a_1781_, v_a_1782_, v_a_1783_, v_a_1784_, v_a_1785_);
lean_dec(v_a_1785_);
lean_dec_ref(v_a_1784_);
lean_dec(v_a_1783_);
lean_dec_ref(v_a_1782_);
lean_dec(v_a_1781_);
lean_dec_ref(v_a_1780_);
lean_dec(v_a_1779_);
lean_dec_ref(v_a_1778_);
lean_dec(v_a_1777_);
lean_dec(v_a_1776_);
lean_dec_ref(v_a_1775_);
return v_res_1787_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5(lean_object* v_00_u03b1_1788_, lean_object* v_x_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_){
_start:
{
lean_object* v___x_1802_; 
v___x_1802_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_x_1789_);
return v___x_1802_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1803_, lean_object* v_x_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_){
_start:
{
lean_object* v_res_1817_; 
v_res_1817_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5(v_00_u03b1_1803_, v_x_1804_, v___y_1805_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
lean_dec(v___y_1815_);
lean_dec_ref(v___y_1814_);
lean_dec(v___y_1813_);
lean_dec_ref(v___y_1812_);
lean_dec(v___y_1811_);
lean_dec_ref(v___y_1810_);
lean_dec(v___y_1809_);
lean_dec_ref(v___y_1808_);
lean_dec(v___y_1807_);
lean_dec(v___y_1806_);
lean_dec_ref(v___y_1805_);
return v_res_1817_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4(lean_object* v_oldTraces_1818_, lean_object* v_data_1819_, lean_object* v_ref_1820_, lean_object* v_msg_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_){
_start:
{
lean_object* v___x_1834_; 
v___x_1834_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(v_oldTraces_1818_, v_data_1819_, v_ref_1820_, v_msg_1821_, v___y_1829_, v___y_1830_, v___y_1831_, v___y_1832_);
return v___x_1834_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___boxed(lean_object* v_oldTraces_1835_, lean_object* v_data_1836_, lean_object* v_ref_1837_, lean_object* v_msg_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_){
_start:
{
lean_object* v_res_1851_; 
v_res_1851_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4(v_oldTraces_1835_, v_data_1836_, v_ref_1837_, v_msg_1838_, v___y_1839_, v___y_1840_, v___y_1841_, v___y_1842_, v___y_1843_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_);
lean_dec(v___y_1849_);
lean_dec_ref(v___y_1848_);
lean_dec(v___y_1847_);
lean_dec_ref(v___y_1846_);
lean_dec(v___y_1845_);
lean_dec_ref(v___y_1844_);
lean_dec(v___y_1843_);
lean_dec_ref(v___y_1842_);
lean_dec(v___y_1841_);
lean_dec(v___y_1840_);
lean_dec_ref(v___y_1839_);
return v_res_1851_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1853_; lean_object* v___x_1854_; 
v___x_1853_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__0));
v___x_1854_ = l_Lean_stringToMessageData(v___x_1853_);
return v___x_1854_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0(lean_object* v_name_1855_, lean_object* v_x_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_){
_start:
{
lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; 
v___x_1869_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1);
v___x_1870_ = l_Lean_MessageData_ofName(v_name_1855_);
v___x_1871_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1871_, 0, v___x_1869_);
lean_ctor_set(v___x_1871_, 1, v___x_1870_);
v___x_1872_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1872_, 0, v___x_1871_);
return v___x_1872_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed(lean_object* v_name_1873_, lean_object* v_x_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_){
_start:
{
lean_object* v_res_1887_; 
v_res_1887_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0(v_name_1873_, v_x_1874_, v___y_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_, v___y_1881_, v___y_1882_, v___y_1883_, v___y_1884_, v___y_1885_);
lean_dec(v___y_1885_);
lean_dec_ref(v___y_1884_);
lean_dec(v___y_1883_);
lean_dec_ref(v___y_1882_);
lean_dec(v___y_1881_);
lean_dec_ref(v___y_1880_);
lean_dec(v___y_1879_);
lean_dec_ref(v___y_1878_);
lean_dec(v___y_1877_);
lean_dec(v___y_1876_);
lean_dec_ref(v___y_1875_);
lean_dec_ref(v_x_1874_);
return v_res_1887_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0(lean_object* v_e_1888_){
_start:
{
if (lean_obj_tag(v_e_1888_) == 0)
{
uint8_t v___x_1889_; 
v___x_1889_ = 2;
return v___x_1889_;
}
else
{
lean_object* v_a_1890_; uint8_t v___x_1891_; 
v_a_1890_ = lean_ctor_get(v_e_1888_, 0);
v___x_1891_ = lean_unbox(v_a_1890_);
if (v___x_1891_ == 0)
{
uint8_t v___x_1892_; 
v___x_1892_ = 1;
return v___x_1892_;
}
else
{
uint8_t v___x_1893_; 
v___x_1893_ = 0;
return v___x_1893_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0___boxed(lean_object* v_e_1894_){
_start:
{
uint8_t v_res_1895_; lean_object* v_r_1896_; 
v_res_1895_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0(v_e_1894_);
lean_dec_ref(v_e_1894_);
v_r_1896_ = lean_box(v_res_1895_);
return v_r_1896_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(lean_object* v_cls_1897_, uint8_t v_collapsed_1898_, lean_object* v_tag_1899_, lean_object* v_opts_1900_, uint8_t v_clsEnabled_1901_, lean_object* v_oldTraces_1902_, lean_object* v_msg_1903_, lean_object* v_resStartStop_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_){
_start:
{
lean_object* v_fst_1917_; lean_object* v_snd_1918_; lean_object* v___y_1920_; lean_object* v___y_1921_; lean_object* v_data_1922_; lean_object* v_fst_1933_; lean_object* v_snd_1934_; lean_object* v___x_1935_; uint8_t v___x_1936_; lean_object* v___y_1938_; lean_object* v_a_1939_; uint8_t v___y_1954_; double v___y_1986_; 
v_fst_1917_ = lean_ctor_get(v_resStartStop_1904_, 0);
lean_inc(v_fst_1917_);
v_snd_1918_ = lean_ctor_get(v_resStartStop_1904_, 1);
lean_inc(v_snd_1918_);
lean_dec_ref(v_resStartStop_1904_);
v_fst_1933_ = lean_ctor_get(v_snd_1918_, 0);
lean_inc(v_fst_1933_);
v_snd_1934_ = lean_ctor_get(v_snd_1918_, 1);
lean_inc(v_snd_1934_);
lean_dec(v_snd_1918_);
v___x_1935_ = l_Lean_trace_profiler;
v___x_1936_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1900_, v___x_1935_);
if (v___x_1936_ == 0)
{
v___y_1954_ = v___x_1936_;
goto v___jp_1953_;
}
else
{
lean_object* v___x_1991_; uint8_t v___x_1992_; 
v___x_1991_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1992_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1900_, v___x_1991_);
if (v___x_1992_ == 0)
{
lean_object* v___x_1993_; lean_object* v___x_1994_; double v___x_1995_; double v___x_1996_; double v___x_1997_; 
v___x_1993_ = l_Lean_trace_profiler_threshold;
v___x_1994_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1900_, v___x_1993_);
v___x_1995_ = lean_float_of_nat(v___x_1994_);
v___x_1996_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__2, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__2_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__2);
v___x_1997_ = lean_float_div(v___x_1995_, v___x_1996_);
v___y_1986_ = v___x_1997_;
goto v___jp_1985_;
}
else
{
lean_object* v___x_1998_; lean_object* v___x_1999_; double v___x_2000_; 
v___x_1998_ = l_Lean_trace_profiler_threshold;
v___x_1999_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1900_, v___x_1998_);
v___x_2000_ = lean_float_of_nat(v___x_1999_);
v___y_1986_ = v___x_2000_;
goto v___jp_1985_;
}
}
v___jp_1919_:
{
lean_object* v___x_1923_; 
lean_inc(v___y_1920_);
v___x_1923_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(v_oldTraces_1902_, v_data_1922_, v___y_1920_, v___y_1921_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_);
if (lean_obj_tag(v___x_1923_) == 0)
{
lean_object* v___x_1924_; 
lean_dec_ref_known(v___x_1923_, 1);
v___x_1924_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_fst_1917_);
return v___x_1924_;
}
else
{
lean_object* v_a_1925_; lean_object* v___x_1927_; uint8_t v_isShared_1928_; uint8_t v_isSharedCheck_1932_; 
lean_dec(v_fst_1917_);
v_a_1925_ = lean_ctor_get(v___x_1923_, 0);
v_isSharedCheck_1932_ = !lean_is_exclusive(v___x_1923_);
if (v_isSharedCheck_1932_ == 0)
{
v___x_1927_ = v___x_1923_;
v_isShared_1928_ = v_isSharedCheck_1932_;
goto v_resetjp_1926_;
}
else
{
lean_inc(v_a_1925_);
lean_dec(v___x_1923_);
v___x_1927_ = lean_box(0);
v_isShared_1928_ = v_isSharedCheck_1932_;
goto v_resetjp_1926_;
}
v_resetjp_1926_:
{
lean_object* v___x_1930_; 
if (v_isShared_1928_ == 0)
{
v___x_1930_ = v___x_1927_;
goto v_reusejp_1929_;
}
else
{
lean_object* v_reuseFailAlloc_1931_; 
v_reuseFailAlloc_1931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1931_, 0, v_a_1925_);
v___x_1930_ = v_reuseFailAlloc_1931_;
goto v_reusejp_1929_;
}
v_reusejp_1929_:
{
return v___x_1930_;
}
}
}
}
v___jp_1937_:
{
uint8_t v_result_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; double v___x_1943_; lean_object* v_data_1944_; 
v_result_1940_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0(v_fst_1917_);
v___x_1941_ = lean_box(v_result_1940_);
v___x_1942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1942_, 0, v___x_1941_);
v___x_1943_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0);
lean_inc_ref(v_tag_1899_);
lean_inc_ref(v___x_1942_);
lean_inc(v_cls_1897_);
v_data_1944_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1944_, 0, v_cls_1897_);
lean_ctor_set(v_data_1944_, 1, v___x_1942_);
lean_ctor_set(v_data_1944_, 2, v_tag_1899_);
lean_ctor_set_float(v_data_1944_, sizeof(void*)*3, v___x_1943_);
lean_ctor_set_float(v_data_1944_, sizeof(void*)*3 + 8, v___x_1943_);
lean_ctor_set_uint8(v_data_1944_, sizeof(void*)*3 + 16, v_collapsed_1898_);
if (v___x_1936_ == 0)
{
lean_dec_ref_known(v___x_1942_, 1);
lean_dec(v_snd_1934_);
lean_dec(v_fst_1933_);
lean_dec_ref(v_tag_1899_);
lean_dec(v_cls_1897_);
v___y_1920_ = v___y_1938_;
v___y_1921_ = v_a_1939_;
v_data_1922_ = v_data_1944_;
goto v___jp_1919_;
}
else
{
lean_object* v_data_1945_; double v___x_1946_; double v___x_1947_; 
lean_dec_ref_known(v_data_1944_, 3);
v_data_1945_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1945_, 0, v_cls_1897_);
lean_ctor_set(v_data_1945_, 1, v___x_1942_);
lean_ctor_set(v_data_1945_, 2, v_tag_1899_);
v___x_1946_ = lean_unbox_float(v_fst_1933_);
lean_dec(v_fst_1933_);
lean_ctor_set_float(v_data_1945_, sizeof(void*)*3, v___x_1946_);
v___x_1947_ = lean_unbox_float(v_snd_1934_);
lean_dec(v_snd_1934_);
lean_ctor_set_float(v_data_1945_, sizeof(void*)*3 + 8, v___x_1947_);
lean_ctor_set_uint8(v_data_1945_, sizeof(void*)*3 + 16, v_collapsed_1898_);
v___y_1920_ = v___y_1938_;
v___y_1921_ = v_a_1939_;
v_data_1922_ = v_data_1945_;
goto v___jp_1919_;
}
}
v___jp_1948_:
{
lean_object* v_ref_1949_; lean_object* v___x_1950_; 
v_ref_1949_ = lean_ctor_get(v___y_1914_, 2);
lean_inc(v___y_1915_);
lean_inc_ref(v___y_1914_);
lean_inc(v___y_1913_);
lean_inc_ref(v___y_1912_);
lean_inc(v___y_1911_);
lean_inc_ref(v___y_1910_);
lean_inc(v___y_1909_);
lean_inc_ref(v___y_1908_);
lean_inc(v___y_1907_);
lean_inc(v___y_1906_);
lean_inc_ref(v___y_1905_);
lean_inc(v_fst_1917_);
v___x_1950_ = lean_apply_13(v_msg_1903_, v_fst_1917_, v___y_1905_, v___y_1906_, v___y_1907_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_, lean_box(0));
if (lean_obj_tag(v___x_1950_) == 0)
{
lean_object* v_a_1951_; 
v_a_1951_ = lean_ctor_get(v___x_1950_, 0);
lean_inc(v_a_1951_);
lean_dec_ref_known(v___x_1950_, 1);
v___y_1938_ = v_ref_1949_;
v_a_1939_ = v_a_1951_;
goto v___jp_1937_;
}
else
{
lean_object* v___x_1952_; 
lean_dec_ref_known(v___x_1950_, 1);
v___x_1952_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1);
v___y_1938_ = v_ref_1949_;
v_a_1939_ = v___x_1952_;
goto v___jp_1937_;
}
}
v___jp_1953_:
{
if (v_clsEnabled_1901_ == 0)
{
if (v___y_1954_ == 0)
{
lean_object* v___x_1955_; lean_object* v_traceState_1956_; lean_object* v_env_1957_; lean_object* v_nextMacroScope_1958_; lean_object* v_ngen_1959_; lean_object* v_auxDeclNGen_1960_; lean_object* v_cache_1961_; lean_object* v_recordedDeps_1962_; lean_object* v_messages_1963_; lean_object* v_infoState_1964_; lean_object* v_snapshotTasks_1965_; lean_object* v___x_1967_; uint8_t v_isShared_1968_; uint8_t v_isSharedCheck_1984_; 
lean_dec(v_snd_1934_);
lean_dec(v_fst_1933_);
lean_dec_ref(v_msg_1903_);
lean_dec_ref(v_tag_1899_);
lean_dec(v_cls_1897_);
v___x_1955_ = lean_st_ref_take(v___y_1915_);
v_traceState_1956_ = lean_ctor_get(v___x_1955_, 4);
v_env_1957_ = lean_ctor_get(v___x_1955_, 0);
v_nextMacroScope_1958_ = lean_ctor_get(v___x_1955_, 1);
v_ngen_1959_ = lean_ctor_get(v___x_1955_, 2);
v_auxDeclNGen_1960_ = lean_ctor_get(v___x_1955_, 3);
v_cache_1961_ = lean_ctor_get(v___x_1955_, 5);
v_recordedDeps_1962_ = lean_ctor_get(v___x_1955_, 6);
v_messages_1963_ = lean_ctor_get(v___x_1955_, 7);
v_infoState_1964_ = lean_ctor_get(v___x_1955_, 8);
v_snapshotTasks_1965_ = lean_ctor_get(v___x_1955_, 9);
v_isSharedCheck_1984_ = !lean_is_exclusive(v___x_1955_);
if (v_isSharedCheck_1984_ == 0)
{
v___x_1967_ = v___x_1955_;
v_isShared_1968_ = v_isSharedCheck_1984_;
goto v_resetjp_1966_;
}
else
{
lean_inc(v_snapshotTasks_1965_);
lean_inc(v_infoState_1964_);
lean_inc(v_messages_1963_);
lean_inc(v_recordedDeps_1962_);
lean_inc(v_cache_1961_);
lean_inc(v_traceState_1956_);
lean_inc(v_auxDeclNGen_1960_);
lean_inc(v_ngen_1959_);
lean_inc(v_nextMacroScope_1958_);
lean_inc(v_env_1957_);
lean_dec(v___x_1955_);
v___x_1967_ = lean_box(0);
v_isShared_1968_ = v_isSharedCheck_1984_;
goto v_resetjp_1966_;
}
v_resetjp_1966_:
{
uint64_t v_tid_1969_; lean_object* v_traces_1970_; lean_object* v___x_1972_; uint8_t v_isShared_1973_; uint8_t v_isSharedCheck_1983_; 
v_tid_1969_ = lean_ctor_get_uint64(v_traceState_1956_, sizeof(void*)*1);
v_traces_1970_ = lean_ctor_get(v_traceState_1956_, 0);
v_isSharedCheck_1983_ = !lean_is_exclusive(v_traceState_1956_);
if (v_isSharedCheck_1983_ == 0)
{
v___x_1972_ = v_traceState_1956_;
v_isShared_1973_ = v_isSharedCheck_1983_;
goto v_resetjp_1971_;
}
else
{
lean_inc(v_traces_1970_);
lean_dec(v_traceState_1956_);
v___x_1972_ = lean_box(0);
v_isShared_1973_ = v_isSharedCheck_1983_;
goto v_resetjp_1971_;
}
v_resetjp_1971_:
{
lean_object* v___x_1974_; lean_object* v___x_1976_; 
v___x_1974_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1902_, v_traces_1970_);
lean_dec_ref(v_traces_1970_);
if (v_isShared_1973_ == 0)
{
lean_ctor_set(v___x_1972_, 0, v___x_1974_);
v___x_1976_ = v___x_1972_;
goto v_reusejp_1975_;
}
else
{
lean_object* v_reuseFailAlloc_1982_; 
v_reuseFailAlloc_1982_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1982_, 0, v___x_1974_);
lean_ctor_set_uint64(v_reuseFailAlloc_1982_, sizeof(void*)*1, v_tid_1969_);
v___x_1976_ = v_reuseFailAlloc_1982_;
goto v_reusejp_1975_;
}
v_reusejp_1975_:
{
lean_object* v___x_1978_; 
if (v_isShared_1968_ == 0)
{
lean_ctor_set(v___x_1967_, 4, v___x_1976_);
v___x_1978_ = v___x_1967_;
goto v_reusejp_1977_;
}
else
{
lean_object* v_reuseFailAlloc_1981_; 
v_reuseFailAlloc_1981_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1981_, 0, v_env_1957_);
lean_ctor_set(v_reuseFailAlloc_1981_, 1, v_nextMacroScope_1958_);
lean_ctor_set(v_reuseFailAlloc_1981_, 2, v_ngen_1959_);
lean_ctor_set(v_reuseFailAlloc_1981_, 3, v_auxDeclNGen_1960_);
lean_ctor_set(v_reuseFailAlloc_1981_, 4, v___x_1976_);
lean_ctor_set(v_reuseFailAlloc_1981_, 5, v_cache_1961_);
lean_ctor_set(v_reuseFailAlloc_1981_, 6, v_recordedDeps_1962_);
lean_ctor_set(v_reuseFailAlloc_1981_, 7, v_messages_1963_);
lean_ctor_set(v_reuseFailAlloc_1981_, 8, v_infoState_1964_);
lean_ctor_set(v_reuseFailAlloc_1981_, 9, v_snapshotTasks_1965_);
v___x_1978_ = v_reuseFailAlloc_1981_;
goto v_reusejp_1977_;
}
v_reusejp_1977_:
{
lean_object* v___x_1979_; lean_object* v___x_1980_; 
v___x_1979_ = lean_st_ref_put(v___y_1915_, v___x_1978_);
v___x_1980_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_fst_1917_);
return v___x_1980_;
}
}
}
}
}
else
{
goto v___jp_1948_;
}
}
else
{
goto v___jp_1948_;
}
}
v___jp_1985_:
{
double v___x_1987_; double v___x_1988_; double v___x_1989_; uint8_t v___x_1990_; 
v___x_1987_ = lean_unbox_float(v_snd_1934_);
v___x_1988_ = lean_unbox_float(v_fst_1933_);
v___x_1989_ = lean_float_sub(v___x_1987_, v___x_1988_);
v___x_1990_ = lean_float_decLt(v___y_1986_, v___x_1989_);
v___y_1954_ = v___x_1990_;
goto v___jp_1953_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0___boxed(lean_object** _args){
lean_object* v_cls_2001_ = _args[0];
lean_object* v_collapsed_2002_ = _args[1];
lean_object* v_tag_2003_ = _args[2];
lean_object* v_opts_2004_ = _args[3];
lean_object* v_clsEnabled_2005_ = _args[4];
lean_object* v_oldTraces_2006_ = _args[5];
lean_object* v_msg_2007_ = _args[6];
lean_object* v_resStartStop_2008_ = _args[7];
lean_object* v___y_2009_ = _args[8];
lean_object* v___y_2010_ = _args[9];
lean_object* v___y_2011_ = _args[10];
lean_object* v___y_2012_ = _args[11];
lean_object* v___y_2013_ = _args[12];
lean_object* v___y_2014_ = _args[13];
lean_object* v___y_2015_ = _args[14];
lean_object* v___y_2016_ = _args[15];
lean_object* v___y_2017_ = _args[16];
lean_object* v___y_2018_ = _args[17];
lean_object* v___y_2019_ = _args[18];
lean_object* v___y_2020_ = _args[19];
_start:
{
uint8_t v_collapsed_boxed_2021_; uint8_t v_clsEnabled_boxed_2022_; lean_object* v_res_2023_; 
v_collapsed_boxed_2021_ = lean_unbox(v_collapsed_2002_);
v_clsEnabled_boxed_2022_ = lean_unbox(v_clsEnabled_2005_);
v_res_2023_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v_cls_2001_, v_collapsed_boxed_2021_, v_tag_2003_, v_opts_2004_, v_clsEnabled_boxed_2022_, v_oldTraces_2006_, v_msg_2007_, v_resStartStop_2008_, v___y_2009_, v___y_2010_, v___y_2011_, v___y_2012_, v___y_2013_, v___y_2014_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_);
lean_dec(v___y_2019_);
lean_dec_ref(v___y_2018_);
lean_dec(v___y_2017_);
lean_dec_ref(v___y_2016_);
lean_dec(v___y_2015_);
lean_dec_ref(v___y_2014_);
lean_dec(v___y_2013_);
lean_dec_ref(v___y_2012_);
lean_dec(v___y_2011_);
lean_dec(v___y_2010_);
lean_dec_ref(v___y_2009_);
lean_dec_ref(v_opts_2004_);
return v_res_2023_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1(void){
_start:
{
lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; 
v___x_2028_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2029_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__10));
v___x_2030_ = l_Lean_Name_append(v___x_2029_, v___x_2028_);
return v___x_2030_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3(void){
_start:
{
lean_object* v___x_2032_; lean_object* v___x_2033_; 
v___x_2032_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__2));
v___x_2033_ = l_Lean_stringToMessageData(v___x_2032_);
return v___x_2033_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline(lean_object* v_a_2034_, lean_object* v_a_2035_, lean_object* v_a_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_, lean_object* v_a_2039_, lean_object* v_a_2040_, lean_object* v_a_2041_, lean_object* v_a_2042_, lean_object* v_a_2043_, lean_object* v_a_2044_){
_start:
{
uint8_t v___y_2047_; uint8_t v___y_2048_; lean_object* v___y_2049_; uint8_t v___y_2065_; lean_object* v___y_2066_; lean_object* v___y_2067_; lean_object* v___y_2068_; lean_object* v___y_2069_; lean_object* v___y_2070_; lean_object* v___y_2071_; lean_object* v___y_2072_; lean_object* v___y_2073_; lean_object* v___y_2074_; uint8_t v___y_2075_; lean_object* v___y_2076_; lean_object* v___y_2077_; lean_object* v___y_2078_; lean_object* v___y_2079_; uint8_t v___y_2080_; lean_object* v___y_2081_; lean_object* v___y_2082_; lean_object* v___y_2083_; lean_object* v___y_2084_; uint8_t v___y_2085_; lean_object* v_a_2086_; uint8_t v___y_2096_; lean_object* v___y_2097_; lean_object* v___y_2098_; lean_object* v___y_2099_; lean_object* v___y_2100_; lean_object* v___y_2101_; lean_object* v___y_2102_; lean_object* v___y_2103_; lean_object* v___y_2104_; lean_object* v___y_2105_; uint8_t v___y_2106_; lean_object* v___y_2107_; lean_object* v___y_2108_; lean_object* v___y_2109_; lean_object* v___y_2110_; lean_object* v___y_2111_; uint8_t v___y_2112_; lean_object* v___y_2113_; lean_object* v___y_2114_; lean_object* v___y_2115_; uint8_t v___y_2116_; lean_object* v_a_2117_; uint8_t v___y_2130_; lean_object* v___y_2131_; lean_object* v___y_2132_; lean_object* v___y_2133_; lean_object* v___y_2134_; lean_object* v___y_2135_; lean_object* v___y_2136_; lean_object* v___y_2137_; lean_object* v___y_2138_; lean_object* v___y_2139_; uint8_t v___y_2140_; lean_object* v___y_2141_; lean_object* v___y_2142_; lean_object* v___y_2143_; lean_object* v___y_2144_; uint8_t v___y_2145_; lean_object* v___y_2146_; lean_object* v___y_2147_; lean_object* v___y_2148_; uint8_t v___y_2149_; lean_object* v___y_2191_; uint8_t v___y_2192_; lean_object* v___y_2193_; lean_object* v___y_2194_; lean_object* v___y_2195_; lean_object* v___y_2196_; lean_object* v___y_2197_; lean_object* v___y_2198_; lean_object* v___y_2199_; lean_object* v___y_2200_; lean_object* v___y_2201_; lean_object* v___y_2202_; lean_object* v___y_2203_; lean_object* v___y_2241_; lean_object* v___y_2242_; lean_object* v___y_2243_; lean_object* v___y_2244_; lean_object* v___y_2245_; lean_object* v___y_2246_; lean_object* v___y_2247_; uint8_t v___y_2248_; lean_object* v___y_2249_; lean_object* v___y_2250_; lean_object* v___y_2251_; lean_object* v___y_2252_; lean_object* v___y_2253_; lean_object* v___y_2254_; lean_object* v___y_2266_; lean_object* v___y_2267_; lean_object* v___y_2268_; lean_object* v___y_2269_; uint8_t v___y_2270_; lean_object* v___y_2271_; lean_object* v___y_2272_; lean_object* v___y_2273_; lean_object* v___y_2274_; lean_object* v___y_2275_; uint8_t v___y_2276_; lean_object* v___y_2277_; uint8_t v___y_2278_; lean_object* v___y_2279_; lean_object* v___y_2280_; lean_object* v___y_2281_; lean_object* v___y_2282_; lean_object* v___y_2283_; lean_object* v___y_2284_; lean_object* v___y_2285_; lean_object* v___y_2286_; lean_object* v_a_2287_; lean_object* v___y_2297_; lean_object* v___y_2298_; lean_object* v___y_2299_; lean_object* v___y_2300_; uint8_t v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v___y_2304_; lean_object* v___y_2305_; uint8_t v___y_2306_; lean_object* v___y_2307_; uint8_t v___y_2308_; lean_object* v___y_2309_; lean_object* v___y_2310_; lean_object* v___y_2311_; lean_object* v___y_2312_; lean_object* v___y_2313_; lean_object* v___y_2314_; lean_object* v___y_2315_; lean_object* v___y_2316_; lean_object* v___y_2317_; lean_object* v_a_2318_; lean_object* v___y_2331_; lean_object* v___y_2332_; lean_object* v___y_2333_; lean_object* v___y_2334_; uint8_t v___y_2335_; lean_object* v___y_2336_; lean_object* v___y_2337_; lean_object* v___y_2338_; lean_object* v___y_2339_; uint8_t v___y_2340_; lean_object* v___y_2341_; lean_object* v___y_2342_; uint8_t v___y_2343_; lean_object* v___y_2344_; lean_object* v___y_2345_; lean_object* v___y_2346_; lean_object* v___y_2347_; lean_object* v___y_2348_; lean_object* v___y_2349_; lean_object* v___y_2350_; lean_object* v___y_2392_; uint8_t v_fixedInt_2393_; uint8_t v___y_2394_; lean_object* v___y_2395_; lean_object* v___y_2396_; lean_object* v___y_2397_; lean_object* v___y_2398_; lean_object* v___y_2399_; lean_object* v___y_2400_; lean_object* v___y_2401_; lean_object* v___y_2402_; lean_object* v___y_2403_; lean_object* v___y_2404_; lean_object* v___y_2405_; lean_object* v___y_2424_; lean_object* v___y_2425_; lean_object* v___y_2426_; lean_object* v___y_2427_; lean_object* v___y_2428_; uint8_t v___y_2429_; lean_object* v___y_2430_; lean_object* v___y_2431_; lean_object* v___y_2432_; lean_object* v___y_2433_; lean_object* v___y_2434_; lean_object* v___y_2435_; lean_object* v___y_2436_; lean_object* v___y_2437_; lean_object* v___y_2450_; lean_object* v___y_2451_; lean_object* v___y_2452_; lean_object* v___y_2453_; lean_object* v___y_2454_; lean_object* v___y_2455_; lean_object* v___y_2456_; lean_object* v___y_2457_; uint8_t v___y_2458_; lean_object* v___y_2459_; uint8_t v___y_2460_; lean_object* v___y_2461_; lean_object* v___y_2462_; lean_object* v___y_2463_; uint8_t v___y_2464_; lean_object* v___y_2465_; lean_object* v___y_2466_; lean_object* v___y_2467_; lean_object* v___y_2468_; lean_object* v___y_2469_; lean_object* v___y_2470_; lean_object* v_a_2471_; lean_object* v___y_2481_; lean_object* v___y_2482_; lean_object* v___y_2483_; lean_object* v___y_2484_; lean_object* v___y_2485_; lean_object* v___y_2486_; lean_object* v___y_2487_; lean_object* v___y_2488_; lean_object* v___y_2489_; uint8_t v___y_2490_; lean_object* v___y_2491_; uint8_t v___y_2492_; lean_object* v___y_2493_; lean_object* v___y_2494_; lean_object* v___y_2495_; uint8_t v___y_2496_; lean_object* v___y_2497_; lean_object* v___y_2498_; lean_object* v___y_2499_; lean_object* v___y_2500_; lean_object* v___y_2501_; lean_object* v_a_2502_; lean_object* v___y_2515_; lean_object* v___y_2516_; lean_object* v___y_2517_; lean_object* v___y_2518_; lean_object* v___y_2519_; lean_object* v___y_2520_; lean_object* v___y_2521_; uint8_t v___y_2522_; lean_object* v___y_2523_; uint8_t v___y_2524_; lean_object* v___y_2525_; lean_object* v___y_2526_; lean_object* v___y_2527_; lean_object* v___y_2528_; uint8_t v___y_2529_; lean_object* v___y_2530_; lean_object* v___y_2531_; lean_object* v___y_2532_; lean_object* v___y_2533_; lean_object* v___y_2534_; lean_object* v___y_2576_; uint8_t v_fixedInt_2577_; uint8_t v_enums_2578_; uint8_t v___y_2579_; lean_object* v___y_2580_; lean_object* v___y_2581_; lean_object* v___y_2582_; lean_object* v___y_2583_; lean_object* v___y_2584_; lean_object* v___y_2585_; lean_object* v___y_2586_; lean_object* v___y_2587_; lean_object* v___y_2588_; lean_object* v___y_2589_; lean_object* v___y_2590_; lean_object* v___y_2609_; lean_object* v___y_2610_; lean_object* v___y_2611_; lean_object* v___y_2612_; lean_object* v___y_2613_; lean_object* v___y_2614_; uint8_t v___y_2615_; lean_object* v___y_2616_; lean_object* v___y_2617_; lean_object* v___y_2618_; lean_object* v___y_2619_; lean_object* v___y_2620_; lean_object* v___y_2621_; lean_object* v___y_2622_; lean_object* v___y_2636_; lean_object* v___y_2637_; lean_object* v___y_2638_; uint8_t v___y_2639_; uint8_t v___y_2640_; lean_object* v___y_2641_; lean_object* v___y_2642_; lean_object* v___y_2643_; lean_object* v___y_2644_; lean_object* v___y_2645_; lean_object* v___y_2646_; lean_object* v___y_2647_; uint8_t v___y_2648_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v___y_2651_; lean_object* v___y_2652_; lean_object* v___y_2653_; lean_object* v___y_2654_; lean_object* v___y_2655_; lean_object* v___y_2656_; lean_object* v_a_2657_; lean_object* v___y_2667_; lean_object* v___y_2668_; lean_object* v___y_2669_; uint8_t v___y_2670_; uint8_t v___y_2671_; lean_object* v___y_2672_; lean_object* v___y_2673_; lean_object* v___y_2674_; lean_object* v___y_2675_; lean_object* v___y_2676_; lean_object* v___y_2677_; lean_object* v___y_2678_; lean_object* v___y_2679_; uint8_t v___y_2680_; lean_object* v___y_2681_; lean_object* v___y_2682_; lean_object* v___y_2683_; lean_object* v___y_2684_; lean_object* v___y_2685_; lean_object* v___y_2686_; lean_object* v___y_2687_; lean_object* v_a_2688_; lean_object* v___y_2701_; lean_object* v___y_2702_; lean_object* v___y_2703_; uint8_t v___y_2704_; uint8_t v___y_2705_; lean_object* v___y_2706_; lean_object* v___y_2707_; lean_object* v___y_2708_; lean_object* v___y_2709_; lean_object* v___y_2710_; lean_object* v___y_2711_; uint8_t v___y_2712_; lean_object* v___y_2713_; lean_object* v___y_2714_; lean_object* v___y_2715_; lean_object* v___y_2716_; lean_object* v___y_2717_; lean_object* v___y_2718_; lean_object* v___y_2719_; lean_object* v___y_2720_; lean_object* v___y_2762_; uint8_t v_structures_2763_; uint8_t v_fixedInt_2764_; uint8_t v_enums_2765_; uint8_t v___y_2766_; lean_object* v___y_2767_; lean_object* v___y_2768_; lean_object* v___y_2769_; lean_object* v___y_2770_; lean_object* v___y_2771_; lean_object* v___y_2772_; lean_object* v___y_2773_; lean_object* v___y_2774_; lean_object* v___y_2775_; lean_object* v___y_2776_; lean_object* v___y_2777_; lean_object* v___y_2796_; lean_object* v___y_2797_; lean_object* v___y_2798_; lean_object* v___y_2799_; lean_object* v___y_2800_; uint8_t v___y_2801_; lean_object* v___y_2802_; lean_object* v___y_2803_; lean_object* v___y_2804_; lean_object* v___y_2805_; lean_object* v___y_2806_; lean_object* v___y_2807_; lean_object* v___y_2808_; lean_object* v___y_2809_; lean_object* v___y_2824_; lean_object* v___y_2825_; lean_object* v___y_2826_; lean_object* v___y_2827_; lean_object* v___y_2828_; uint8_t v___y_2829_; lean_object* v___y_2830_; lean_object* v___y_2831_; lean_object* v___y_2832_; uint8_t v___y_2833_; lean_object* v___y_2834_; lean_object* v___y_2835_; lean_object* v___y_2836_; lean_object* v___y_2837_; lean_object* v___y_2838_; lean_object* v___y_2839_; lean_object* v___y_2840_; uint8_t v___y_2841_; lean_object* v___y_2842_; lean_object* v___y_2843_; lean_object* v___y_2844_; lean_object* v_a_2845_; lean_object* v___y_2858_; lean_object* v___y_2859_; lean_object* v___y_2860_; lean_object* v___y_2861_; lean_object* v___y_2862_; uint8_t v___y_2863_; lean_object* v___y_2864_; lean_object* v___y_2865_; lean_object* v___y_2866_; uint8_t v___y_2867_; lean_object* v___y_2868_; lean_object* v___y_2869_; lean_object* v___y_2870_; lean_object* v___y_2871_; lean_object* v___y_2872_; lean_object* v___y_2873_; uint8_t v___y_2874_; lean_object* v___y_2875_; lean_object* v___y_2876_; lean_object* v___y_2877_; lean_object* v___y_2878_; lean_object* v_a_2879_; lean_object* v___y_2889_; lean_object* v___y_2890_; lean_object* v___y_2891_; lean_object* v___y_2892_; lean_object* v___y_2893_; lean_object* v___y_2894_; uint8_t v___y_2895_; lean_object* v___y_2896_; lean_object* v___y_2897_; lean_object* v___y_2898_; uint8_t v___y_2899_; lean_object* v___y_2900_; lean_object* v___y_2901_; lean_object* v___y_2902_; lean_object* v___y_2903_; lean_object* v___y_2904_; uint8_t v___y_2905_; lean_object* v___y_2906_; lean_object* v___y_2907_; lean_object* v___y_2908_; lean_object* v___y_2950_; lean_object* v___y_2951_; lean_object* v___y_2952_; lean_object* v___y_2953_; lean_object* v___y_2954_; lean_object* v___y_2955_; lean_object* v___y_2956_; lean_object* v___y_2957_; lean_object* v___y_2958_; lean_object* v___y_2959_; lean_object* v___y_2960_; lean_object* v___y_2961_; lean_object* v___y_2962_; uint8_t v___y_2996_; lean_object* v___y_2997_; lean_object* v___y_2998_; lean_object* v___y_2999_; lean_object* v___y_3000_; lean_object* v___y_3001_; lean_object* v___y_3002_; lean_object* v___y_3003_; lean_object* v___y_3004_; lean_object* v___y_3005_; lean_object* v___y_3006_; lean_object* v___y_3007_; lean_object* v___y_3008_; lean_object* v___y_3009_; lean_object* v___y_3010_; lean_object* v___y_3011_; lean_object* v___y_3012_; lean_object* v___y_3013_; uint8_t v___y_3014_; lean_object* v___y_3015_; lean_object* v_a_3016_; lean_object* v___y_3026_; uint8_t v___y_3027_; lean_object* v___y_3028_; lean_object* v___y_3029_; lean_object* v___y_3030_; lean_object* v___y_3031_; lean_object* v___y_3032_; lean_object* v___y_3033_; lean_object* v___y_3034_; lean_object* v___y_3035_; lean_object* v___y_3036_; lean_object* v___y_3037_; lean_object* v___y_3038_; lean_object* v___y_3039_; lean_object* v___y_3040_; lean_object* v___y_3041_; lean_object* v___y_3042_; lean_object* v___y_3043_; uint8_t v___y_3044_; lean_object* v___y_3045_; lean_object* v_a_3046_; uint8_t v___y_3059_; lean_object* v___y_3060_; lean_object* v___y_3061_; lean_object* v___y_3062_; lean_object* v___y_3063_; lean_object* v___y_3064_; lean_object* v___y_3065_; lean_object* v___y_3066_; lean_object* v___y_3067_; lean_object* v___y_3068_; lean_object* v___y_3069_; lean_object* v___y_3070_; lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v___y_3073_; lean_object* v___y_3074_; uint8_t v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3077_; lean_object* v___y_3119_; lean_object* v___y_3120_; lean_object* v___y_3121_; lean_object* v___y_3122_; lean_object* v___y_3123_; lean_object* v___y_3124_; lean_object* v___y_3125_; lean_object* v___y_3126_; lean_object* v___y_3127_; lean_object* v___y_3128_; lean_object* v___y_3129_; lean_object* v___y_3130_; uint8_t v___y_3149_; lean_object* v___y_3150_; lean_object* v___y_3151_; lean_object* v___y_3152_; lean_object* v___y_3153_; lean_object* v___y_3154_; lean_object* v___y_3155_; lean_object* v___y_3156_; lean_object* v___y_3157_; lean_object* v___y_3158_; lean_object* v___y_3159_; lean_object* v___y_3160_; lean_object* v___y_3161_; lean_object* v___y_3162_; lean_object* v___y_3174_; uint8_t v___y_3175_; lean_object* v___y_3176_; lean_object* v___y_3177_; lean_object* v___y_3178_; lean_object* v___y_3179_; lean_object* v___y_3180_; lean_object* v___y_3181_; lean_object* v___y_3182_; lean_object* v___y_3183_; lean_object* v___y_3184_; lean_object* v___y_3185_; lean_object* v___y_3186_; lean_object* v___y_3187_; uint8_t v___y_3188_; lean_object* v___y_3189_; lean_object* v___y_3190_; uint8_t v___y_3191_; lean_object* v___y_3192_; lean_object* v___y_3193_; lean_object* v___y_3194_; lean_object* v_a_3195_; lean_object* v___y_3205_; uint8_t v___y_3206_; lean_object* v___y_3207_; lean_object* v___y_3208_; lean_object* v___y_3209_; lean_object* v___y_3210_; lean_object* v___y_3211_; lean_object* v___y_3212_; lean_object* v___y_3213_; lean_object* v___y_3214_; lean_object* v___y_3215_; lean_object* v___y_3216_; lean_object* v___y_3217_; lean_object* v___y_3218_; uint8_t v___y_3219_; lean_object* v___y_3220_; lean_object* v___y_3221_; uint8_t v___y_3222_; lean_object* v___y_3223_; lean_object* v___y_3224_; lean_object* v___y_3225_; lean_object* v_a_3226_; lean_object* v___y_3239_; uint8_t v___y_3240_; lean_object* v___y_3241_; lean_object* v___y_3242_; lean_object* v___y_3243_; lean_object* v___y_3244_; lean_object* v___y_3245_; lean_object* v___y_3246_; lean_object* v___y_3247_; lean_object* v___y_3248_; lean_object* v___y_3249_; lean_object* v___y_3250_; lean_object* v___y_3251_; uint8_t v___y_3252_; lean_object* v___y_3253_; uint8_t v___y_3254_; lean_object* v___y_3255_; lean_object* v___y_3256_; lean_object* v___y_3257_; lean_object* v___y_3258_; lean_object* v___y_3300_; lean_object* v___y_3301_; lean_object* v___y_3302_; lean_object* v___y_3303_; lean_object* v___y_3304_; lean_object* v___y_3305_; lean_object* v___y_3306_; lean_object* v___y_3307_; lean_object* v___y_3308_; lean_object* v___y_3309_; lean_object* v___y_3310_; lean_object* v___y_3311_; lean_object* v___y_3330_; lean_object* v___y_3331_; lean_object* v___y_3332_; lean_object* v___y_3333_; lean_object* v___y_3334_; lean_object* v___y_3335_; lean_object* v___y_3336_; lean_object* v___y_3337_; lean_object* v___y_3338_; lean_object* v___y_3339_; lean_object* v___y_3340_; lean_object* v_toCold_3344_; lean_object* v_options_3345_; uint8_t v_hasTrace_3346_; 
v_toCold_3344_ = lean_ctor_get(v_a_2043_, 0);
v_options_3345_ = lean_ctor_get(v_toCold_3344_, 2);
v_hasTrace_3346_ = lean_ctor_get_uint8(v_options_3345_, sizeof(void*)*1);
if (v_hasTrace_3346_ == 0)
{
v___y_3330_ = v_a_2034_;
v___y_3331_ = v_a_2035_;
v___y_3332_ = v_a_2036_;
v___y_3333_ = v_a_2037_;
v___y_3334_ = v_a_2038_;
v___y_3335_ = v_a_2039_;
v___y_3336_ = v_a_2040_;
v___y_3337_ = v_a_2041_;
v___y_3338_ = v_a_2042_;
v___y_3339_ = v_a_2043_;
v___y_3340_ = v_a_2044_;
goto v___jp_3329_;
}
else
{
lean_object* v_inheritedTraceOptions_3347_; lean_object* v_cls_3348_; lean_object* v___x_3349_; uint8_t v___x_3350_; 
v_inheritedTraceOptions_3347_ = lean_ctor_get(v_toCold_3344_, 11);
v_cls_3348_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_3349_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_3350_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3347_, v_options_3345_, v___x_3349_);
if (v___x_3350_ == 0)
{
v___y_3330_ = v_a_2034_;
v___y_3331_ = v_a_2035_;
v___y_3332_ = v_a_2036_;
v___y_3333_ = v_a_2037_;
v___y_3334_ = v_a_2038_;
v___y_3335_ = v_a_2039_;
v___y_3336_ = v_a_2040_;
v___y_3337_ = v_a_2041_;
v___y_3338_ = v_a_2042_;
v___y_3339_ = v_a_2043_;
v___y_3340_ = v_a_2044_;
goto v___jp_3329_;
}
else
{
lean_object* v___x_3351_; lean_object* v___x_3352_; 
v___x_3351_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3);
v___x_3352_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(v_cls_3348_, v___x_3351_, v_a_2041_, v_a_2042_, v_a_2043_, v_a_2044_);
if (lean_obj_tag(v___x_3352_) == 0)
{
lean_dec_ref_known(v___x_3352_, 1);
v___y_3330_ = v_a_2034_;
v___y_3331_ = v_a_2035_;
v___y_3332_ = v_a_2036_;
v___y_3333_ = v_a_2037_;
v___y_3334_ = v_a_2038_;
v___y_3335_ = v_a_2039_;
v___y_3336_ = v_a_2040_;
v___y_3337_ = v_a_2041_;
v___y_3338_ = v_a_2042_;
v___y_3339_ = v_a_2043_;
v___y_3340_ = v_a_2044_;
goto v___jp_3329_;
}
else
{
lean_object* v_a_3353_; lean_object* v___x_3355_; uint8_t v_isShared_3356_; uint8_t v_isSharedCheck_3360_; 
v_a_3353_ = lean_ctor_get(v___x_3352_, 0);
v_isSharedCheck_3360_ = !lean_is_exclusive(v___x_3352_);
if (v_isSharedCheck_3360_ == 0)
{
v___x_3355_ = v___x_3352_;
v_isShared_3356_ = v_isSharedCheck_3360_;
goto v_resetjp_3354_;
}
else
{
lean_inc(v_a_3353_);
lean_dec(v___x_3352_);
v___x_3355_ = lean_box(0);
v_isShared_3356_ = v_isSharedCheck_3360_;
goto v_resetjp_3354_;
}
v_resetjp_3354_:
{
lean_object* v___x_3358_; 
if (v_isShared_3356_ == 0)
{
v___x_3358_ = v___x_3355_;
goto v_reusejp_3357_;
}
else
{
lean_object* v_reuseFailAlloc_3359_; 
v_reuseFailAlloc_3359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3359_, 0, v_a_3353_);
v___x_3358_ = v_reuseFailAlloc_3359_;
goto v_reusejp_3357_;
}
v_reusejp_3357_:
{
return v___x_3358_;
}
}
}
}
}
v___jp_2046_:
{
if (lean_obj_tag(v___y_2049_) == 0)
{
lean_object* v_a_2050_; lean_object* v___x_2052_; uint8_t v_isShared_2053_; uint8_t v_isSharedCheck_2063_; 
v_a_2050_ = lean_ctor_get(v___y_2049_, 0);
v_isSharedCheck_2063_ = !lean_is_exclusive(v___y_2049_);
if (v_isSharedCheck_2063_ == 0)
{
v___x_2052_ = v___y_2049_;
v_isShared_2053_ = v_isSharedCheck_2063_;
goto v_resetjp_2051_;
}
else
{
lean_inc(v_a_2050_);
lean_dec(v___y_2049_);
v___x_2052_ = lean_box(0);
v_isShared_2053_ = v_isSharedCheck_2063_;
goto v_resetjp_2051_;
}
v_resetjp_2051_:
{
uint8_t v___x_2054_; 
v___x_2054_ = lean_unbox(v_a_2050_);
lean_dec(v_a_2050_);
if (v___x_2054_ == 0)
{
lean_object* v___x_2055_; lean_object* v___x_2057_; 
v___x_2055_ = lean_box(v___y_2048_);
if (v_isShared_2053_ == 0)
{
lean_ctor_set(v___x_2052_, 0, v___x_2055_);
v___x_2057_ = v___x_2052_;
goto v_reusejp_2056_;
}
else
{
lean_object* v_reuseFailAlloc_2058_; 
v_reuseFailAlloc_2058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2058_, 0, v___x_2055_);
v___x_2057_ = v_reuseFailAlloc_2058_;
goto v_reusejp_2056_;
}
v_reusejp_2056_:
{
return v___x_2057_;
}
}
else
{
lean_object* v___x_2059_; lean_object* v___x_2061_; 
v___x_2059_ = lean_box(v___y_2047_);
if (v_isShared_2053_ == 0)
{
lean_ctor_set(v___x_2052_, 0, v___x_2059_);
v___x_2061_ = v___x_2052_;
goto v_reusejp_2060_;
}
else
{
lean_object* v_reuseFailAlloc_2062_; 
v_reuseFailAlloc_2062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2062_, 0, v___x_2059_);
v___x_2061_ = v_reuseFailAlloc_2062_;
goto v_reusejp_2060_;
}
v_reusejp_2060_:
{
return v___x_2061_;
}
}
}
}
else
{
return v___y_2049_;
}
}
v___jp_2064_:
{
lean_object* v___x_2087_; double v___x_2088_; double v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; 
v___x_2087_ = lean_io_get_num_heartbeats();
v___x_2088_ = lean_float_of_nat(v___y_2081_);
v___x_2089_ = lean_float_of_nat(v___x_2087_);
v___x_2090_ = lean_box_float(v___x_2088_);
v___x_2091_ = lean_box_float(v___x_2089_);
v___x_2092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2092_, 0, v___x_2090_);
lean_ctor_set(v___x_2092_, 1, v___x_2091_);
v___x_2093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2093_, 0, v_a_2086_);
lean_ctor_set(v___x_2093_, 1, v___x_2092_);
lean_inc_ref(v___y_2074_);
lean_inc(v___y_2072_);
v___x_2094_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2072_, v___y_2080_, v___y_2074_, v___y_2069_, v___y_2065_, v___y_2082_, v___y_2083_, v___x_2093_, v___y_2067_, v___y_2077_, v___y_2071_, v___y_2084_, v___y_2066_, v___y_2073_, v___y_2079_, v___y_2076_, v___y_2068_, v___y_2070_, v___y_2078_);
v___y_2047_ = v___y_2075_;
v___y_2048_ = v___y_2085_;
v___y_2049_ = v___x_2094_;
goto v___jp_2046_;
}
v___jp_2095_:
{
lean_object* v___x_2118_; double v___x_2119_; double v___x_2120_; double v___x_2121_; double v___x_2122_; double v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; 
v___x_2118_ = lean_io_mono_nanos_now();
v___x_2119_ = lean_float_of_nat(v___y_2108_);
v___x_2120_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_2121_ = lean_float_div(v___x_2119_, v___x_2120_);
v___x_2122_ = lean_float_of_nat(v___x_2118_);
v___x_2123_ = lean_float_div(v___x_2122_, v___x_2120_);
v___x_2124_ = lean_box_float(v___x_2121_);
v___x_2125_ = lean_box_float(v___x_2123_);
v___x_2126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2126_, 0, v___x_2124_);
lean_ctor_set(v___x_2126_, 1, v___x_2125_);
v___x_2127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2127_, 0, v_a_2117_);
lean_ctor_set(v___x_2127_, 1, v___x_2126_);
lean_inc_ref(v___y_2105_);
lean_inc(v___y_2103_);
v___x_2128_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2103_, v___y_2112_, v___y_2105_, v___y_2100_, v___y_2096_, v___y_2113_, v___y_2114_, v___x_2127_, v___y_2098_, v___y_2109_, v___y_2102_, v___y_2115_, v___y_2097_, v___y_2104_, v___y_2111_, v___y_2107_, v___y_2099_, v___y_2101_, v___y_2110_);
v___y_2047_ = v___y_2106_;
v___y_2048_ = v___y_2116_;
v___y_2049_ = v___x_2128_;
goto v___jp_2046_;
}
v___jp_2129_:
{
lean_object* v___x_2150_; lean_object* v_a_2151_; lean_object* v___x_2152_; uint8_t v___x_2153_; 
v___x_2150_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2143_);
v_a_2151_ = lean_ctor_get(v___x_2150_, 0);
lean_inc(v_a_2151_);
lean_dec_ref(v___x_2150_);
v___x_2152_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2153_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2133_, v___x_2152_);
if (v___x_2153_ == 0)
{
lean_object* v___x_2154_; lean_object* v___x_2155_; 
v___x_2154_ = lean_io_mono_nanos_now();
lean_inc(v___y_2143_);
lean_inc_ref(v___y_2135_);
lean_inc(v___y_2134_);
lean_inc_ref(v___y_2141_);
lean_inc(v___y_2146_);
lean_inc_ref(v___y_2138_);
lean_inc(v___y_2131_);
lean_inc_ref(v___y_2148_);
lean_inc(v___y_2136_);
lean_inc(v___y_2142_);
lean_inc_ref(v___y_2132_);
v___x_2155_ = lean_apply_12(v___y_2144_, v___y_2132_, v___y_2142_, v___y_2136_, v___y_2148_, v___y_2131_, v___y_2138_, v___y_2146_, v___y_2141_, v___y_2134_, v___y_2135_, v___y_2143_, lean_box(0));
if (lean_obj_tag(v___x_2155_) == 0)
{
lean_object* v_a_2156_; lean_object* v___x_2158_; uint8_t v_isShared_2159_; uint8_t v_isSharedCheck_2163_; 
v_a_2156_ = lean_ctor_get(v___x_2155_, 0);
v_isSharedCheck_2163_ = !lean_is_exclusive(v___x_2155_);
if (v_isSharedCheck_2163_ == 0)
{
v___x_2158_ = v___x_2155_;
v_isShared_2159_ = v_isSharedCheck_2163_;
goto v_resetjp_2157_;
}
else
{
lean_inc(v_a_2156_);
lean_dec(v___x_2155_);
v___x_2158_ = lean_box(0);
v_isShared_2159_ = v_isSharedCheck_2163_;
goto v_resetjp_2157_;
}
v_resetjp_2157_:
{
lean_object* v___x_2161_; 
if (v_isShared_2159_ == 0)
{
lean_ctor_set_tag(v___x_2158_, 1);
v___x_2161_ = v___x_2158_;
goto v_reusejp_2160_;
}
else
{
lean_object* v_reuseFailAlloc_2162_; 
v_reuseFailAlloc_2162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2162_, 0, v_a_2156_);
v___x_2161_ = v_reuseFailAlloc_2162_;
goto v_reusejp_2160_;
}
v_reusejp_2160_:
{
v___y_2096_ = v___y_2130_;
v___y_2097_ = v___y_2131_;
v___y_2098_ = v___y_2132_;
v___y_2099_ = v___y_2134_;
v___y_2100_ = v___y_2133_;
v___y_2101_ = v___y_2135_;
v___y_2102_ = v___y_2136_;
v___y_2103_ = v___y_2137_;
v___y_2104_ = v___y_2138_;
v___y_2105_ = v___y_2139_;
v___y_2106_ = v___y_2140_;
v___y_2107_ = v___y_2141_;
v___y_2108_ = v___x_2154_;
v___y_2109_ = v___y_2142_;
v___y_2110_ = v___y_2143_;
v___y_2111_ = v___y_2146_;
v___y_2112_ = v___y_2145_;
v___y_2113_ = v_a_2151_;
v___y_2114_ = v___y_2147_;
v___y_2115_ = v___y_2148_;
v___y_2116_ = v___y_2149_;
v_a_2117_ = v___x_2161_;
goto v___jp_2095_;
}
}
}
else
{
lean_object* v_a_2164_; lean_object* v___x_2166_; uint8_t v_isShared_2167_; uint8_t v_isSharedCheck_2171_; 
v_a_2164_ = lean_ctor_get(v___x_2155_, 0);
v_isSharedCheck_2171_ = !lean_is_exclusive(v___x_2155_);
if (v_isSharedCheck_2171_ == 0)
{
v___x_2166_ = v___x_2155_;
v_isShared_2167_ = v_isSharedCheck_2171_;
goto v_resetjp_2165_;
}
else
{
lean_inc(v_a_2164_);
lean_dec(v___x_2155_);
v___x_2166_ = lean_box(0);
v_isShared_2167_ = v_isSharedCheck_2171_;
goto v_resetjp_2165_;
}
v_resetjp_2165_:
{
lean_object* v___x_2169_; 
if (v_isShared_2167_ == 0)
{
lean_ctor_set_tag(v___x_2166_, 0);
v___x_2169_ = v___x_2166_;
goto v_reusejp_2168_;
}
else
{
lean_object* v_reuseFailAlloc_2170_; 
v_reuseFailAlloc_2170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2170_, 0, v_a_2164_);
v___x_2169_ = v_reuseFailAlloc_2170_;
goto v_reusejp_2168_;
}
v_reusejp_2168_:
{
v___y_2096_ = v___y_2130_;
v___y_2097_ = v___y_2131_;
v___y_2098_ = v___y_2132_;
v___y_2099_ = v___y_2134_;
v___y_2100_ = v___y_2133_;
v___y_2101_ = v___y_2135_;
v___y_2102_ = v___y_2136_;
v___y_2103_ = v___y_2137_;
v___y_2104_ = v___y_2138_;
v___y_2105_ = v___y_2139_;
v___y_2106_ = v___y_2140_;
v___y_2107_ = v___y_2141_;
v___y_2108_ = v___x_2154_;
v___y_2109_ = v___y_2142_;
v___y_2110_ = v___y_2143_;
v___y_2111_ = v___y_2146_;
v___y_2112_ = v___y_2145_;
v___y_2113_ = v_a_2151_;
v___y_2114_ = v___y_2147_;
v___y_2115_ = v___y_2148_;
v___y_2116_ = v___y_2149_;
v_a_2117_ = v___x_2169_;
goto v___jp_2095_;
}
}
}
}
else
{
lean_object* v___x_2172_; lean_object* v___x_2173_; 
v___x_2172_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2143_);
lean_inc_ref(v___y_2135_);
lean_inc(v___y_2134_);
lean_inc_ref(v___y_2141_);
lean_inc(v___y_2146_);
lean_inc_ref(v___y_2138_);
lean_inc(v___y_2131_);
lean_inc_ref(v___y_2148_);
lean_inc(v___y_2136_);
lean_inc(v___y_2142_);
lean_inc_ref(v___y_2132_);
v___x_2173_ = lean_apply_12(v___y_2144_, v___y_2132_, v___y_2142_, v___y_2136_, v___y_2148_, v___y_2131_, v___y_2138_, v___y_2146_, v___y_2141_, v___y_2134_, v___y_2135_, v___y_2143_, lean_box(0));
if (lean_obj_tag(v___x_2173_) == 0)
{
lean_object* v_a_2174_; lean_object* v___x_2176_; uint8_t v_isShared_2177_; uint8_t v_isSharedCheck_2181_; 
v_a_2174_ = lean_ctor_get(v___x_2173_, 0);
v_isSharedCheck_2181_ = !lean_is_exclusive(v___x_2173_);
if (v_isSharedCheck_2181_ == 0)
{
v___x_2176_ = v___x_2173_;
v_isShared_2177_ = v_isSharedCheck_2181_;
goto v_resetjp_2175_;
}
else
{
lean_inc(v_a_2174_);
lean_dec(v___x_2173_);
v___x_2176_ = lean_box(0);
v_isShared_2177_ = v_isSharedCheck_2181_;
goto v_resetjp_2175_;
}
v_resetjp_2175_:
{
lean_object* v___x_2179_; 
if (v_isShared_2177_ == 0)
{
lean_ctor_set_tag(v___x_2176_, 1);
v___x_2179_ = v___x_2176_;
goto v_reusejp_2178_;
}
else
{
lean_object* v_reuseFailAlloc_2180_; 
v_reuseFailAlloc_2180_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2180_, 0, v_a_2174_);
v___x_2179_ = v_reuseFailAlloc_2180_;
goto v_reusejp_2178_;
}
v_reusejp_2178_:
{
v___y_2065_ = v___y_2130_;
v___y_2066_ = v___y_2131_;
v___y_2067_ = v___y_2132_;
v___y_2068_ = v___y_2134_;
v___y_2069_ = v___y_2133_;
v___y_2070_ = v___y_2135_;
v___y_2071_ = v___y_2136_;
v___y_2072_ = v___y_2137_;
v___y_2073_ = v___y_2138_;
v___y_2074_ = v___y_2139_;
v___y_2075_ = v___y_2140_;
v___y_2076_ = v___y_2141_;
v___y_2077_ = v___y_2142_;
v___y_2078_ = v___y_2143_;
v___y_2079_ = v___y_2146_;
v___y_2080_ = v___y_2145_;
v___y_2081_ = v___x_2172_;
v___y_2082_ = v_a_2151_;
v___y_2083_ = v___y_2147_;
v___y_2084_ = v___y_2148_;
v___y_2085_ = v___y_2149_;
v_a_2086_ = v___x_2179_;
goto v___jp_2064_;
}
}
}
else
{
lean_object* v_a_2182_; lean_object* v___x_2184_; uint8_t v_isShared_2185_; uint8_t v_isSharedCheck_2189_; 
v_a_2182_ = lean_ctor_get(v___x_2173_, 0);
v_isSharedCheck_2189_ = !lean_is_exclusive(v___x_2173_);
if (v_isSharedCheck_2189_ == 0)
{
v___x_2184_ = v___x_2173_;
v_isShared_2185_ = v_isSharedCheck_2189_;
goto v_resetjp_2183_;
}
else
{
lean_inc(v_a_2182_);
lean_dec(v___x_2173_);
v___x_2184_ = lean_box(0);
v_isShared_2185_ = v_isSharedCheck_2189_;
goto v_resetjp_2183_;
}
v_resetjp_2183_:
{
lean_object* v___x_2187_; 
if (v_isShared_2185_ == 0)
{
lean_ctor_set_tag(v___x_2184_, 0);
v___x_2187_ = v___x_2184_;
goto v_reusejp_2186_;
}
else
{
lean_object* v_reuseFailAlloc_2188_; 
v_reuseFailAlloc_2188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2188_, 0, v_a_2182_);
v___x_2187_ = v_reuseFailAlloc_2188_;
goto v_reusejp_2186_;
}
v_reusejp_2186_:
{
v___y_2065_ = v___y_2130_;
v___y_2066_ = v___y_2131_;
v___y_2067_ = v___y_2132_;
v___y_2068_ = v___y_2134_;
v___y_2069_ = v___y_2133_;
v___y_2070_ = v___y_2135_;
v___y_2071_ = v___y_2136_;
v___y_2072_ = v___y_2137_;
v___y_2073_ = v___y_2138_;
v___y_2074_ = v___y_2139_;
v___y_2075_ = v___y_2140_;
v___y_2076_ = v___y_2141_;
v___y_2077_ = v___y_2142_;
v___y_2078_ = v___y_2143_;
v___y_2079_ = v___y_2146_;
v___y_2080_ = v___y_2145_;
v___y_2081_ = v___x_2172_;
v___y_2082_ = v_a_2151_;
v___y_2083_ = v___y_2147_;
v___y_2084_ = v___y_2148_;
v___y_2085_ = v___y_2149_;
v_a_2086_ = v___x_2187_;
goto v___jp_2064_;
}
}
}
}
}
v___jp_2190_:
{
lean_object* v___x_2204_; lean_object* v_a_2205_; lean_object* v___x_2206_; 
v___x_2204_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg(v___y_2193_);
v_a_2205_ = lean_ctor_get(v___x_2204_, 0);
lean_inc(v_a_2205_);
lean_dec_ref(v___x_2204_);
v___x_2206_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline(v_a_2205_, v___y_2193_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_);
lean_dec(v_a_2205_);
if (lean_obj_tag(v___x_2206_) == 0)
{
lean_object* v_a_2207_; uint8_t v___x_2208_; 
v_a_2207_ = lean_ctor_get(v___x_2206_, 0);
v___x_2208_ = lean_unbox(v_a_2207_);
if (v___x_2208_ == 0)
{
uint8_t v_shortCircuit_2209_; 
v_shortCircuit_2209_ = lean_ctor_get_uint8(v___y_2191_, sizeof(void*)*3 + 9);
if (v_shortCircuit_2209_ == 0)
{
return v___x_2206_;
}
else
{
lean_object* v___x_2210_; lean_object* v_toCold_2211_; lean_object* v_options_2212_; uint8_t v_hasTrace_2213_; 
lean_inc(v_a_2207_);
lean_dec_ref_known(v___x_2206_, 1);
v___x_2210_ = l_Lean_Meta_Tactic_BVDecide_Normalize_shortCircuitPass;
v_toCold_2211_ = lean_ctor_get(v___y_2202_, 0);
v_options_2212_ = lean_ctor_get(v_toCold_2211_, 2);
v_hasTrace_2213_ = lean_ctor_get_uint8(v_options_2212_, sizeof(void*)*1);
if (v_hasTrace_2213_ == 0)
{
lean_object* v_run_x27_2214_; lean_object* v___x_2215_; uint8_t v___x_2216_; 
v_run_x27_2214_ = lean_ctor_get(v___x_2210_, 1);
lean_inc_ref(v_run_x27_2214_);
lean_inc(v___y_2203_);
lean_inc_ref(v___y_2202_);
lean_inc(v___y_2201_);
lean_inc_ref(v___y_2200_);
lean_inc(v___y_2199_);
lean_inc_ref(v___y_2198_);
lean_inc(v___y_2197_);
lean_inc_ref(v___y_2196_);
lean_inc(v___y_2195_);
lean_inc(v___y_2194_);
lean_inc_ref(v___y_2193_);
v___x_2215_ = lean_apply_12(v_run_x27_2214_, v___y_2193_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, lean_box(0));
v___x_2216_ = lean_unbox(v_a_2207_);
lean_dec(v_a_2207_);
v___y_2047_ = v___y_2192_;
v___y_2048_ = v___x_2216_;
v___y_2049_ = v___x_2215_;
goto v___jp_2046_;
}
else
{
lean_object* v_name_2217_; lean_object* v_run_x27_2218_; lean_object* v_inheritedTraceOptions_2219_; lean_object* v___f_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; uint8_t v___x_2224_; 
v_name_2217_ = lean_ctor_get(v___x_2210_, 0);
v_run_x27_2218_ = lean_ctor_get(v___x_2210_, 1);
v_inheritedTraceOptions_2219_ = lean_ctor_get(v_toCold_2211_, 11);
lean_inc(v_name_2217_);
v___f_2220_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2220_, 0, v_name_2217_);
v___x_2221_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2222_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_2223_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2224_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2219_, v_options_2212_, v___x_2223_);
if (v___x_2224_ == 0)
{
lean_object* v___x_2225_; uint8_t v___x_2226_; 
v___x_2225_ = l_Lean_trace_profiler;
v___x_2226_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2212_, v___x_2225_);
if (v___x_2226_ == 0)
{
lean_object* v___x_2227_; uint8_t v___x_2228_; 
lean_dec_ref(v___f_2220_);
lean_inc_ref(v_run_x27_2218_);
lean_inc(v___y_2203_);
lean_inc_ref(v___y_2202_);
lean_inc(v___y_2201_);
lean_inc_ref(v___y_2200_);
lean_inc(v___y_2199_);
lean_inc_ref(v___y_2198_);
lean_inc(v___y_2197_);
lean_inc_ref(v___y_2196_);
lean_inc(v___y_2195_);
lean_inc(v___y_2194_);
lean_inc_ref(v___y_2193_);
v___x_2227_ = lean_apply_12(v_run_x27_2218_, v___y_2193_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, lean_box(0));
v___x_2228_ = lean_unbox(v_a_2207_);
lean_dec(v_a_2207_);
v___y_2047_ = v___y_2192_;
v___y_2048_ = v___x_2228_;
v___y_2049_ = v___x_2227_;
goto v___jp_2046_;
}
else
{
uint8_t v___x_2229_; 
v___x_2229_ = lean_unbox(v_a_2207_);
lean_dec(v_a_2207_);
lean_inc_ref(v_run_x27_2218_);
v___y_2130_ = v___x_2224_;
v___y_2131_ = v___y_2197_;
v___y_2132_ = v___y_2193_;
v___y_2133_ = v_options_2212_;
v___y_2134_ = v___y_2201_;
v___y_2135_ = v___y_2202_;
v___y_2136_ = v___y_2195_;
v___y_2137_ = v___x_2221_;
v___y_2138_ = v___y_2198_;
v___y_2139_ = v___x_2222_;
v___y_2140_ = v___y_2192_;
v___y_2141_ = v___y_2200_;
v___y_2142_ = v___y_2194_;
v___y_2143_ = v___y_2203_;
v___y_2144_ = v_run_x27_2218_;
v___y_2145_ = v_hasTrace_2213_;
v___y_2146_ = v___y_2199_;
v___y_2147_ = v___f_2220_;
v___y_2148_ = v___y_2196_;
v___y_2149_ = v___x_2229_;
goto v___jp_2129_;
}
}
else
{
uint8_t v___x_2230_; 
v___x_2230_ = lean_unbox(v_a_2207_);
lean_dec(v_a_2207_);
lean_inc_ref(v_run_x27_2218_);
v___y_2130_ = v___x_2224_;
v___y_2131_ = v___y_2197_;
v___y_2132_ = v___y_2193_;
v___y_2133_ = v_options_2212_;
v___y_2134_ = v___y_2201_;
v___y_2135_ = v___y_2202_;
v___y_2136_ = v___y_2195_;
v___y_2137_ = v___x_2221_;
v___y_2138_ = v___y_2198_;
v___y_2139_ = v___x_2222_;
v___y_2140_ = v___y_2192_;
v___y_2141_ = v___y_2200_;
v___y_2142_ = v___y_2194_;
v___y_2143_ = v___y_2203_;
v___y_2144_ = v_run_x27_2218_;
v___y_2145_ = v_hasTrace_2213_;
v___y_2146_ = v___y_2199_;
v___y_2147_ = v___f_2220_;
v___y_2148_ = v___y_2196_;
v___y_2149_ = v___x_2230_;
goto v___jp_2129_;
}
}
}
}
else
{
lean_object* v___x_2232_; uint8_t v_isShared_2233_; uint8_t v_isSharedCheck_2238_; 
v_isSharedCheck_2238_ = !lean_is_exclusive(v___x_2206_);
if (v_isSharedCheck_2238_ == 0)
{
lean_object* v_unused_2239_; 
v_unused_2239_ = lean_ctor_get(v___x_2206_, 0);
lean_dec(v_unused_2239_);
v___x_2232_ = v___x_2206_;
v_isShared_2233_ = v_isSharedCheck_2238_;
goto v_resetjp_2231_;
}
else
{
lean_dec(v___x_2206_);
v___x_2232_ = lean_box(0);
v_isShared_2233_ = v_isSharedCheck_2238_;
goto v_resetjp_2231_;
}
v_resetjp_2231_:
{
lean_object* v___x_2234_; lean_object* v___x_2236_; 
v___x_2234_ = lean_box(v___y_2192_);
if (v_isShared_2233_ == 0)
{
lean_ctor_set(v___x_2232_, 0, v___x_2234_);
v___x_2236_ = v___x_2232_;
goto v_reusejp_2235_;
}
else
{
lean_object* v_reuseFailAlloc_2237_; 
v_reuseFailAlloc_2237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2237_, 0, v___x_2234_);
v___x_2236_ = v_reuseFailAlloc_2237_;
goto v_reusejp_2235_;
}
v_reusejp_2235_:
{
return v___x_2236_;
}
}
}
}
else
{
return v___x_2206_;
}
}
v___jp_2240_:
{
if (lean_obj_tag(v___y_2254_) == 0)
{
lean_object* v_a_2255_; lean_object* v___x_2257_; uint8_t v_isShared_2258_; uint8_t v_isSharedCheck_2264_; 
v_a_2255_ = lean_ctor_get(v___y_2254_, 0);
v_isSharedCheck_2264_ = !lean_is_exclusive(v___y_2254_);
if (v_isSharedCheck_2264_ == 0)
{
v___x_2257_ = v___y_2254_;
v_isShared_2258_ = v_isSharedCheck_2264_;
goto v_resetjp_2256_;
}
else
{
lean_inc(v_a_2255_);
lean_dec(v___y_2254_);
v___x_2257_ = lean_box(0);
v_isShared_2258_ = v_isSharedCheck_2264_;
goto v_resetjp_2256_;
}
v_resetjp_2256_:
{
uint8_t v___x_2259_; 
v___x_2259_ = lean_unbox(v_a_2255_);
lean_dec(v_a_2255_);
if (v___x_2259_ == 0)
{
lean_del_object(v___x_2257_);
v___y_2191_ = v___y_2250_;
v___y_2192_ = v___y_2248_;
v___y_2193_ = v___y_2252_;
v___y_2194_ = v___y_2247_;
v___y_2195_ = v___y_2242_;
v___y_2196_ = v___y_2243_;
v___y_2197_ = v___y_2251_;
v___y_2198_ = v___y_2253_;
v___y_2199_ = v___y_2246_;
v___y_2200_ = v___y_2244_;
v___y_2201_ = v___y_2249_;
v___y_2202_ = v___y_2245_;
v___y_2203_ = v___y_2241_;
goto v___jp_2190_;
}
else
{
lean_object* v___x_2260_; lean_object* v___x_2262_; 
v___x_2260_ = lean_box(v___y_2248_);
if (v_isShared_2258_ == 0)
{
lean_ctor_set(v___x_2257_, 0, v___x_2260_);
v___x_2262_ = v___x_2257_;
goto v_reusejp_2261_;
}
else
{
lean_object* v_reuseFailAlloc_2263_; 
v_reuseFailAlloc_2263_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2263_, 0, v___x_2260_);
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
else
{
return v___y_2254_;
}
}
v___jp_2265_:
{
lean_object* v___x_2288_; double v___x_2289_; double v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; 
v___x_2288_ = lean_io_get_num_heartbeats();
v___x_2289_ = lean_float_of_nat(v___y_2275_);
v___x_2290_ = lean_float_of_nat(v___x_2288_);
v___x_2291_ = lean_box_float(v___x_2289_);
v___x_2292_ = lean_box_float(v___x_2290_);
v___x_2293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2293_, 0, v___x_2291_);
lean_ctor_set(v___x_2293_, 1, v___x_2292_);
v___x_2294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2294_, 0, v_a_2287_);
lean_ctor_set(v___x_2294_, 1, v___x_2293_);
lean_inc_ref(v___y_2274_);
lean_inc(v___y_2286_);
v___x_2295_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2286_, v___y_2276_, v___y_2274_, v___y_2284_, v___y_2270_, v___y_2281_, v___y_2273_, v___x_2294_, v___y_2283_, v___y_2277_, v___y_2267_, v___y_2269_, v___y_2282_, v___y_2285_, v___y_2272_, v___y_2268_, v___y_2279_, v___y_2271_, v___y_2266_);
v___y_2241_ = v___y_2266_;
v___y_2242_ = v___y_2267_;
v___y_2243_ = v___y_2269_;
v___y_2244_ = v___y_2268_;
v___y_2245_ = v___y_2271_;
v___y_2246_ = v___y_2272_;
v___y_2247_ = v___y_2277_;
v___y_2248_ = v___y_2278_;
v___y_2249_ = v___y_2279_;
v___y_2250_ = v___y_2280_;
v___y_2251_ = v___y_2282_;
v___y_2252_ = v___y_2283_;
v___y_2253_ = v___y_2285_;
v___y_2254_ = v___x_2295_;
goto v___jp_2240_;
}
v___jp_2296_:
{
lean_object* v___x_2319_; double v___x_2320_; double v___x_2321_; double v___x_2322_; double v___x_2323_; double v___x_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; 
v___x_2319_ = lean_io_mono_nanos_now();
v___x_2320_ = lean_float_of_nat(v___y_2316_);
v___x_2321_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_2322_ = lean_float_div(v___x_2320_, v___x_2321_);
v___x_2323_ = lean_float_of_nat(v___x_2319_);
v___x_2324_ = lean_float_div(v___x_2323_, v___x_2321_);
v___x_2325_ = lean_box_float(v___x_2322_);
v___x_2326_ = lean_box_float(v___x_2324_);
v___x_2327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2327_, 0, v___x_2325_);
lean_ctor_set(v___x_2327_, 1, v___x_2326_);
v___x_2328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2328_, 0, v_a_2318_);
lean_ctor_set(v___x_2328_, 1, v___x_2327_);
lean_inc_ref(v___y_2305_);
lean_inc(v___y_2317_);
v___x_2329_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2317_, v___y_2306_, v___y_2305_, v___y_2314_, v___y_2301_, v___y_2311_, v___y_2304_, v___x_2328_, v___y_2313_, v___y_2307_, v___y_2298_, v___y_2300_, v___y_2312_, v___y_2315_, v___y_2303_, v___y_2299_, v___y_2309_, v___y_2302_, v___y_2297_);
v___y_2241_ = v___y_2297_;
v___y_2242_ = v___y_2298_;
v___y_2243_ = v___y_2300_;
v___y_2244_ = v___y_2299_;
v___y_2245_ = v___y_2302_;
v___y_2246_ = v___y_2303_;
v___y_2247_ = v___y_2307_;
v___y_2248_ = v___y_2308_;
v___y_2249_ = v___y_2309_;
v___y_2250_ = v___y_2310_;
v___y_2251_ = v___y_2312_;
v___y_2252_ = v___y_2313_;
v___y_2253_ = v___y_2315_;
v___y_2254_ = v___x_2329_;
goto v___jp_2240_;
}
v___jp_2330_:
{
lean_object* v___x_2351_; lean_object* v_a_2352_; lean_object* v___x_2353_; uint8_t v___x_2354_; 
v___x_2351_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2331_);
v_a_2352_ = lean_ctor_get(v___x_2351_, 0);
lean_inc(v_a_2352_);
lean_dec_ref(v___x_2351_);
v___x_2353_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2354_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2348_, v___x_2353_);
if (v___x_2354_ == 0)
{
lean_object* v___x_2355_; lean_object* v___x_2356_; 
v___x_2355_ = lean_io_mono_nanos_now();
lean_inc(v___y_2331_);
lean_inc_ref(v___y_2336_);
lean_inc(v___y_2344_);
lean_inc_ref(v___y_2333_);
lean_inc(v___y_2337_);
lean_inc_ref(v___y_2349_);
lean_inc(v___y_2346_);
lean_inc_ref(v___y_2334_);
lean_inc(v___y_2332_);
lean_inc(v___y_2341_);
lean_inc_ref(v___y_2347_);
v___x_2356_ = lean_apply_12(v___y_2342_, v___y_2347_, v___y_2341_, v___y_2332_, v___y_2334_, v___y_2346_, v___y_2349_, v___y_2337_, v___y_2333_, v___y_2344_, v___y_2336_, v___y_2331_, lean_box(0));
if (lean_obj_tag(v___x_2356_) == 0)
{
lean_object* v_a_2357_; lean_object* v___x_2359_; uint8_t v_isShared_2360_; uint8_t v_isSharedCheck_2364_; 
v_a_2357_ = lean_ctor_get(v___x_2356_, 0);
v_isSharedCheck_2364_ = !lean_is_exclusive(v___x_2356_);
if (v_isSharedCheck_2364_ == 0)
{
v___x_2359_ = v___x_2356_;
v_isShared_2360_ = v_isSharedCheck_2364_;
goto v_resetjp_2358_;
}
else
{
lean_inc(v_a_2357_);
lean_dec(v___x_2356_);
v___x_2359_ = lean_box(0);
v_isShared_2360_ = v_isSharedCheck_2364_;
goto v_resetjp_2358_;
}
v_resetjp_2358_:
{
lean_object* v___x_2362_; 
if (v_isShared_2360_ == 0)
{
lean_ctor_set_tag(v___x_2359_, 1);
v___x_2362_ = v___x_2359_;
goto v_reusejp_2361_;
}
else
{
lean_object* v_reuseFailAlloc_2363_; 
v_reuseFailAlloc_2363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2363_, 0, v_a_2357_);
v___x_2362_ = v_reuseFailAlloc_2363_;
goto v_reusejp_2361_;
}
v_reusejp_2361_:
{
v___y_2297_ = v___y_2331_;
v___y_2298_ = v___y_2332_;
v___y_2299_ = v___y_2333_;
v___y_2300_ = v___y_2334_;
v___y_2301_ = v___y_2335_;
v___y_2302_ = v___y_2336_;
v___y_2303_ = v___y_2337_;
v___y_2304_ = v___y_2338_;
v___y_2305_ = v___y_2339_;
v___y_2306_ = v___y_2340_;
v___y_2307_ = v___y_2341_;
v___y_2308_ = v___y_2343_;
v___y_2309_ = v___y_2344_;
v___y_2310_ = v___y_2345_;
v___y_2311_ = v_a_2352_;
v___y_2312_ = v___y_2346_;
v___y_2313_ = v___y_2347_;
v___y_2314_ = v___y_2348_;
v___y_2315_ = v___y_2349_;
v___y_2316_ = v___x_2355_;
v___y_2317_ = v___y_2350_;
v_a_2318_ = v___x_2362_;
goto v___jp_2296_;
}
}
}
else
{
lean_object* v_a_2365_; lean_object* v___x_2367_; uint8_t v_isShared_2368_; uint8_t v_isSharedCheck_2372_; 
v_a_2365_ = lean_ctor_get(v___x_2356_, 0);
v_isSharedCheck_2372_ = !lean_is_exclusive(v___x_2356_);
if (v_isSharedCheck_2372_ == 0)
{
v___x_2367_ = v___x_2356_;
v_isShared_2368_ = v_isSharedCheck_2372_;
goto v_resetjp_2366_;
}
else
{
lean_inc(v_a_2365_);
lean_dec(v___x_2356_);
v___x_2367_ = lean_box(0);
v_isShared_2368_ = v_isSharedCheck_2372_;
goto v_resetjp_2366_;
}
v_resetjp_2366_:
{
lean_object* v___x_2370_; 
if (v_isShared_2368_ == 0)
{
lean_ctor_set_tag(v___x_2367_, 0);
v___x_2370_ = v___x_2367_;
goto v_reusejp_2369_;
}
else
{
lean_object* v_reuseFailAlloc_2371_; 
v_reuseFailAlloc_2371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2371_, 0, v_a_2365_);
v___x_2370_ = v_reuseFailAlloc_2371_;
goto v_reusejp_2369_;
}
v_reusejp_2369_:
{
v___y_2297_ = v___y_2331_;
v___y_2298_ = v___y_2332_;
v___y_2299_ = v___y_2333_;
v___y_2300_ = v___y_2334_;
v___y_2301_ = v___y_2335_;
v___y_2302_ = v___y_2336_;
v___y_2303_ = v___y_2337_;
v___y_2304_ = v___y_2338_;
v___y_2305_ = v___y_2339_;
v___y_2306_ = v___y_2340_;
v___y_2307_ = v___y_2341_;
v___y_2308_ = v___y_2343_;
v___y_2309_ = v___y_2344_;
v___y_2310_ = v___y_2345_;
v___y_2311_ = v_a_2352_;
v___y_2312_ = v___y_2346_;
v___y_2313_ = v___y_2347_;
v___y_2314_ = v___y_2348_;
v___y_2315_ = v___y_2349_;
v___y_2316_ = v___x_2355_;
v___y_2317_ = v___y_2350_;
v_a_2318_ = v___x_2370_;
goto v___jp_2296_;
}
}
}
}
else
{
lean_object* v___x_2373_; lean_object* v___x_2374_; 
v___x_2373_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2331_);
lean_inc_ref(v___y_2336_);
lean_inc(v___y_2344_);
lean_inc_ref(v___y_2333_);
lean_inc(v___y_2337_);
lean_inc_ref(v___y_2349_);
lean_inc(v___y_2346_);
lean_inc_ref(v___y_2334_);
lean_inc(v___y_2332_);
lean_inc(v___y_2341_);
lean_inc_ref(v___y_2347_);
v___x_2374_ = lean_apply_12(v___y_2342_, v___y_2347_, v___y_2341_, v___y_2332_, v___y_2334_, v___y_2346_, v___y_2349_, v___y_2337_, v___y_2333_, v___y_2344_, v___y_2336_, v___y_2331_, lean_box(0));
if (lean_obj_tag(v___x_2374_) == 0)
{
lean_object* v_a_2375_; lean_object* v___x_2377_; uint8_t v_isShared_2378_; uint8_t v_isSharedCheck_2382_; 
v_a_2375_ = lean_ctor_get(v___x_2374_, 0);
v_isSharedCheck_2382_ = !lean_is_exclusive(v___x_2374_);
if (v_isSharedCheck_2382_ == 0)
{
v___x_2377_ = v___x_2374_;
v_isShared_2378_ = v_isSharedCheck_2382_;
goto v_resetjp_2376_;
}
else
{
lean_inc(v_a_2375_);
lean_dec(v___x_2374_);
v___x_2377_ = lean_box(0);
v_isShared_2378_ = v_isSharedCheck_2382_;
goto v_resetjp_2376_;
}
v_resetjp_2376_:
{
lean_object* v___x_2380_; 
if (v_isShared_2378_ == 0)
{
lean_ctor_set_tag(v___x_2377_, 1);
v___x_2380_ = v___x_2377_;
goto v_reusejp_2379_;
}
else
{
lean_object* v_reuseFailAlloc_2381_; 
v_reuseFailAlloc_2381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2381_, 0, v_a_2375_);
v___x_2380_ = v_reuseFailAlloc_2381_;
goto v_reusejp_2379_;
}
v_reusejp_2379_:
{
v___y_2266_ = v___y_2331_;
v___y_2267_ = v___y_2332_;
v___y_2268_ = v___y_2333_;
v___y_2269_ = v___y_2334_;
v___y_2270_ = v___y_2335_;
v___y_2271_ = v___y_2336_;
v___y_2272_ = v___y_2337_;
v___y_2273_ = v___y_2338_;
v___y_2274_ = v___y_2339_;
v___y_2275_ = v___x_2373_;
v___y_2276_ = v___y_2340_;
v___y_2277_ = v___y_2341_;
v___y_2278_ = v___y_2343_;
v___y_2279_ = v___y_2344_;
v___y_2280_ = v___y_2345_;
v___y_2281_ = v_a_2352_;
v___y_2282_ = v___y_2346_;
v___y_2283_ = v___y_2347_;
v___y_2284_ = v___y_2348_;
v___y_2285_ = v___y_2349_;
v___y_2286_ = v___y_2350_;
v_a_2287_ = v___x_2380_;
goto v___jp_2265_;
}
}
}
else
{
lean_object* v_a_2383_; lean_object* v___x_2385_; uint8_t v_isShared_2386_; uint8_t v_isSharedCheck_2390_; 
v_a_2383_ = lean_ctor_get(v___x_2374_, 0);
v_isSharedCheck_2390_ = !lean_is_exclusive(v___x_2374_);
if (v_isSharedCheck_2390_ == 0)
{
v___x_2385_ = v___x_2374_;
v_isShared_2386_ = v_isSharedCheck_2390_;
goto v_resetjp_2384_;
}
else
{
lean_inc(v_a_2383_);
lean_dec(v___x_2374_);
v___x_2385_ = lean_box(0);
v_isShared_2386_ = v_isSharedCheck_2390_;
goto v_resetjp_2384_;
}
v_resetjp_2384_:
{
lean_object* v___x_2388_; 
if (v_isShared_2386_ == 0)
{
lean_ctor_set_tag(v___x_2385_, 0);
v___x_2388_ = v___x_2385_;
goto v_reusejp_2387_;
}
else
{
lean_object* v_reuseFailAlloc_2389_; 
v_reuseFailAlloc_2389_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2389_, 0, v_a_2383_);
v___x_2388_ = v_reuseFailAlloc_2389_;
goto v_reusejp_2387_;
}
v_reusejp_2387_:
{
v___y_2266_ = v___y_2331_;
v___y_2267_ = v___y_2332_;
v___y_2268_ = v___y_2333_;
v___y_2269_ = v___y_2334_;
v___y_2270_ = v___y_2335_;
v___y_2271_ = v___y_2336_;
v___y_2272_ = v___y_2337_;
v___y_2273_ = v___y_2338_;
v___y_2274_ = v___y_2339_;
v___y_2275_ = v___x_2373_;
v___y_2276_ = v___y_2340_;
v___y_2277_ = v___y_2341_;
v___y_2278_ = v___y_2343_;
v___y_2279_ = v___y_2344_;
v___y_2280_ = v___y_2345_;
v___y_2281_ = v_a_2352_;
v___y_2282_ = v___y_2346_;
v___y_2283_ = v___y_2347_;
v___y_2284_ = v___y_2348_;
v___y_2285_ = v___y_2349_;
v___y_2286_ = v___y_2350_;
v_a_2287_ = v___x_2388_;
goto v___jp_2265_;
}
}
}
}
}
v___jp_2391_:
{
if (v_fixedInt_2393_ == 0)
{
v___y_2191_ = v___y_2392_;
v___y_2192_ = v___y_2394_;
v___y_2193_ = v___y_2395_;
v___y_2194_ = v___y_2396_;
v___y_2195_ = v___y_2397_;
v___y_2196_ = v___y_2398_;
v___y_2197_ = v___y_2399_;
v___y_2198_ = v___y_2400_;
v___y_2199_ = v___y_2401_;
v___y_2200_ = v___y_2402_;
v___y_2201_ = v___y_2403_;
v___y_2202_ = v___y_2404_;
v___y_2203_ = v___y_2405_;
goto v___jp_2190_;
}
else
{
lean_object* v___x_2406_; lean_object* v_toCold_2407_; lean_object* v_options_2408_; uint8_t v_hasTrace_2409_; 
v___x_2406_ = l_Lean_Meta_Tactic_BVDecide_Normalize_intToBitVecPass;
v_toCold_2407_ = lean_ctor_get(v___y_2404_, 0);
v_options_2408_ = lean_ctor_get(v_toCold_2407_, 2);
v_hasTrace_2409_ = lean_ctor_get_uint8(v_options_2408_, sizeof(void*)*1);
if (v_hasTrace_2409_ == 0)
{
lean_object* v_run_x27_2410_; lean_object* v___x_2411_; 
v_run_x27_2410_ = lean_ctor_get(v___x_2406_, 1);
lean_inc_ref(v_run_x27_2410_);
lean_inc(v___y_2405_);
lean_inc_ref(v___y_2404_);
lean_inc(v___y_2403_);
lean_inc_ref(v___y_2402_);
lean_inc(v___y_2401_);
lean_inc_ref(v___y_2400_);
lean_inc(v___y_2399_);
lean_inc_ref(v___y_2398_);
lean_inc(v___y_2397_);
lean_inc(v___y_2396_);
lean_inc_ref(v___y_2395_);
v___x_2411_ = lean_apply_12(v_run_x27_2410_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_, v___y_2400_, v___y_2401_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_, lean_box(0));
v___y_2241_ = v___y_2405_;
v___y_2242_ = v___y_2397_;
v___y_2243_ = v___y_2398_;
v___y_2244_ = v___y_2402_;
v___y_2245_ = v___y_2404_;
v___y_2246_ = v___y_2401_;
v___y_2247_ = v___y_2396_;
v___y_2248_ = v___y_2394_;
v___y_2249_ = v___y_2403_;
v___y_2250_ = v___y_2392_;
v___y_2251_ = v___y_2399_;
v___y_2252_ = v___y_2395_;
v___y_2253_ = v___y_2400_;
v___y_2254_ = v___x_2411_;
goto v___jp_2240_;
}
else
{
lean_object* v_name_2412_; lean_object* v_run_x27_2413_; lean_object* v_inheritedTraceOptions_2414_; lean_object* v___f_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; uint8_t v___x_2419_; 
v_name_2412_ = lean_ctor_get(v___x_2406_, 0);
v_run_x27_2413_ = lean_ctor_get(v___x_2406_, 1);
v_inheritedTraceOptions_2414_ = lean_ctor_get(v_toCold_2407_, 11);
lean_inc(v_name_2412_);
v___f_2415_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2415_, 0, v_name_2412_);
v___x_2416_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2417_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_2418_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2419_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2414_, v_options_2408_, v___x_2418_);
if (v___x_2419_ == 0)
{
lean_object* v___x_2420_; uint8_t v___x_2421_; 
v___x_2420_ = l_Lean_trace_profiler;
v___x_2421_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2408_, v___x_2420_);
if (v___x_2421_ == 0)
{
lean_object* v___x_2422_; 
lean_dec_ref(v___f_2415_);
lean_inc_ref(v_run_x27_2413_);
lean_inc(v___y_2405_);
lean_inc_ref(v___y_2404_);
lean_inc(v___y_2403_);
lean_inc_ref(v___y_2402_);
lean_inc(v___y_2401_);
lean_inc_ref(v___y_2400_);
lean_inc(v___y_2399_);
lean_inc_ref(v___y_2398_);
lean_inc(v___y_2397_);
lean_inc(v___y_2396_);
lean_inc_ref(v___y_2395_);
v___x_2422_ = lean_apply_12(v_run_x27_2413_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_, v___y_2400_, v___y_2401_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_, lean_box(0));
v___y_2241_ = v___y_2405_;
v___y_2242_ = v___y_2397_;
v___y_2243_ = v___y_2398_;
v___y_2244_ = v___y_2402_;
v___y_2245_ = v___y_2404_;
v___y_2246_ = v___y_2401_;
v___y_2247_ = v___y_2396_;
v___y_2248_ = v___y_2394_;
v___y_2249_ = v___y_2403_;
v___y_2250_ = v___y_2392_;
v___y_2251_ = v___y_2399_;
v___y_2252_ = v___y_2395_;
v___y_2253_ = v___y_2400_;
v___y_2254_ = v___x_2422_;
goto v___jp_2240_;
}
else
{
lean_inc_ref(v_run_x27_2413_);
v___y_2331_ = v___y_2405_;
v___y_2332_ = v___y_2397_;
v___y_2333_ = v___y_2402_;
v___y_2334_ = v___y_2398_;
v___y_2335_ = v___x_2419_;
v___y_2336_ = v___y_2404_;
v___y_2337_ = v___y_2401_;
v___y_2338_ = v___f_2415_;
v___y_2339_ = v___x_2417_;
v___y_2340_ = v_hasTrace_2409_;
v___y_2341_ = v___y_2396_;
v___y_2342_ = v_run_x27_2413_;
v___y_2343_ = v___y_2394_;
v___y_2344_ = v___y_2403_;
v___y_2345_ = v___y_2392_;
v___y_2346_ = v___y_2399_;
v___y_2347_ = v___y_2395_;
v___y_2348_ = v_options_2408_;
v___y_2349_ = v___y_2400_;
v___y_2350_ = v___x_2416_;
goto v___jp_2330_;
}
}
else
{
lean_inc_ref(v_run_x27_2413_);
v___y_2331_ = v___y_2405_;
v___y_2332_ = v___y_2397_;
v___y_2333_ = v___y_2402_;
v___y_2334_ = v___y_2398_;
v___y_2335_ = v___x_2419_;
v___y_2336_ = v___y_2404_;
v___y_2337_ = v___y_2401_;
v___y_2338_ = v___f_2415_;
v___y_2339_ = v___x_2417_;
v___y_2340_ = v_hasTrace_2409_;
v___y_2341_ = v___y_2396_;
v___y_2342_ = v_run_x27_2413_;
v___y_2343_ = v___y_2394_;
v___y_2344_ = v___y_2403_;
v___y_2345_ = v___y_2392_;
v___y_2346_ = v___y_2399_;
v___y_2347_ = v___y_2395_;
v___y_2348_ = v_options_2408_;
v___y_2349_ = v___y_2400_;
v___y_2350_ = v___x_2416_;
goto v___jp_2330_;
}
}
}
}
v___jp_2423_:
{
if (lean_obj_tag(v___y_2437_) == 0)
{
lean_object* v_a_2438_; lean_object* v___x_2440_; uint8_t v_isShared_2441_; uint8_t v_isSharedCheck_2448_; 
v_a_2438_ = lean_ctor_get(v___y_2437_, 0);
v_isSharedCheck_2448_ = !lean_is_exclusive(v___y_2437_);
if (v_isSharedCheck_2448_ == 0)
{
v___x_2440_ = v___y_2437_;
v_isShared_2441_ = v_isSharedCheck_2448_;
goto v_resetjp_2439_;
}
else
{
lean_inc(v_a_2438_);
lean_dec(v___y_2437_);
v___x_2440_ = lean_box(0);
v_isShared_2441_ = v_isSharedCheck_2448_;
goto v_resetjp_2439_;
}
v_resetjp_2439_:
{
uint8_t v___x_2442_; 
v___x_2442_ = lean_unbox(v_a_2438_);
lean_dec(v_a_2438_);
if (v___x_2442_ == 0)
{
uint8_t v_fixedInt_2443_; 
lean_del_object(v___x_2440_);
v_fixedInt_2443_ = lean_ctor_get_uint8(v___y_2432_, sizeof(void*)*3 + 6);
v___y_2392_ = v___y_2432_;
v_fixedInt_2393_ = v_fixedInt_2443_;
v___y_2394_ = v___y_2429_;
v___y_2395_ = v___y_2424_;
v___y_2396_ = v___y_2428_;
v___y_2397_ = v___y_2435_;
v___y_2398_ = v___y_2426_;
v___y_2399_ = v___y_2431_;
v___y_2400_ = v___y_2427_;
v___y_2401_ = v___y_2430_;
v___y_2402_ = v___y_2433_;
v___y_2403_ = v___y_2434_;
v___y_2404_ = v___y_2436_;
v___y_2405_ = v___y_2425_;
goto v___jp_2391_;
}
else
{
lean_object* v___x_2444_; lean_object* v___x_2446_; 
v___x_2444_ = lean_box(v___y_2429_);
if (v_isShared_2441_ == 0)
{
lean_ctor_set(v___x_2440_, 0, v___x_2444_);
v___x_2446_ = v___x_2440_;
goto v_reusejp_2445_;
}
else
{
lean_object* v_reuseFailAlloc_2447_; 
v_reuseFailAlloc_2447_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2447_, 0, v___x_2444_);
v___x_2446_ = v_reuseFailAlloc_2447_;
goto v_reusejp_2445_;
}
v_reusejp_2445_:
{
return v___x_2446_;
}
}
}
}
else
{
return v___y_2437_;
}
}
v___jp_2449_:
{
lean_object* v___x_2472_; double v___x_2473_; double v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; 
v___x_2472_ = lean_io_get_num_heartbeats();
v___x_2473_ = lean_float_of_nat(v___y_2467_);
v___x_2474_ = lean_float_of_nat(v___x_2472_);
v___x_2475_ = lean_box_float(v___x_2473_);
v___x_2476_ = lean_box_float(v___x_2474_);
v___x_2477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2477_, 0, v___x_2475_);
lean_ctor_set(v___x_2477_, 1, v___x_2476_);
v___x_2478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2478_, 0, v_a_2471_);
lean_ctor_set(v___x_2478_, 1, v___x_2477_);
lean_inc_ref(v___y_2454_);
lean_inc(v___y_2470_);
v___x_2479_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2470_, v___y_2460_, v___y_2454_, v___y_2456_, v___y_2464_, v___y_2455_, v___y_2463_, v___x_2478_, v___y_2451_, v___y_2457_, v___y_2468_, v___y_2452_, v___y_2461_, v___y_2453_, v___y_2459_, v___y_2466_, v___y_2465_, v___y_2469_, v___y_2450_);
v___y_2424_ = v___y_2451_;
v___y_2425_ = v___y_2450_;
v___y_2426_ = v___y_2452_;
v___y_2427_ = v___y_2453_;
v___y_2428_ = v___y_2457_;
v___y_2429_ = v___y_2458_;
v___y_2430_ = v___y_2459_;
v___y_2431_ = v___y_2461_;
v___y_2432_ = v___y_2462_;
v___y_2433_ = v___y_2466_;
v___y_2434_ = v___y_2465_;
v___y_2435_ = v___y_2468_;
v___y_2436_ = v___y_2469_;
v___y_2437_ = v___x_2479_;
goto v___jp_2423_;
}
v___jp_2480_:
{
lean_object* v___x_2503_; double v___x_2504_; double v___x_2505_; double v___x_2506_; double v___x_2507_; double v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; 
v___x_2503_ = lean_io_mono_nanos_now();
v___x_2504_ = lean_float_of_nat(v___y_2483_);
v___x_2505_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_2506_ = lean_float_div(v___x_2504_, v___x_2505_);
v___x_2507_ = lean_float_of_nat(v___x_2503_);
v___x_2508_ = lean_float_div(v___x_2507_, v___x_2505_);
v___x_2509_ = lean_box_float(v___x_2506_);
v___x_2510_ = lean_box_float(v___x_2508_);
v___x_2511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2511_, 0, v___x_2509_);
lean_ctor_set(v___x_2511_, 1, v___x_2510_);
v___x_2512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2512_, 0, v_a_2502_);
lean_ctor_set(v___x_2512_, 1, v___x_2511_);
lean_inc_ref(v___y_2486_);
lean_inc(v___y_2501_);
v___x_2513_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2501_, v___y_2492_, v___y_2486_, v___y_2488_, v___y_2496_, v___y_2487_, v___y_2495_, v___x_2512_, v___y_2482_, v___y_2489_, v___y_2499_, v___y_2484_, v___y_2493_, v___y_2485_, v___y_2491_, v___y_2498_, v___y_2497_, v___y_2500_, v___y_2481_);
v___y_2424_ = v___y_2482_;
v___y_2425_ = v___y_2481_;
v___y_2426_ = v___y_2484_;
v___y_2427_ = v___y_2485_;
v___y_2428_ = v___y_2489_;
v___y_2429_ = v___y_2490_;
v___y_2430_ = v___y_2491_;
v___y_2431_ = v___y_2493_;
v___y_2432_ = v___y_2494_;
v___y_2433_ = v___y_2498_;
v___y_2434_ = v___y_2497_;
v___y_2435_ = v___y_2499_;
v___y_2436_ = v___y_2500_;
v___y_2437_ = v___x_2513_;
goto v___jp_2423_;
}
v___jp_2514_:
{
lean_object* v___x_2535_; lean_object* v_a_2536_; lean_object* v___x_2537_; uint8_t v___x_2538_; 
v___x_2535_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2515_);
v_a_2536_ = lean_ctor_get(v___x_2535_, 0);
lean_inc(v_a_2536_);
lean_dec_ref(v___x_2535_);
v___x_2537_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2538_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2520_, v___x_2537_);
if (v___x_2538_ == 0)
{
lean_object* v___x_2539_; lean_object* v___x_2540_; 
v___x_2539_ = lean_io_mono_nanos_now();
lean_inc(v___y_2515_);
lean_inc_ref(v___y_2533_);
lean_inc(v___y_2531_);
lean_inc_ref(v___y_2530_);
lean_inc(v___y_2523_);
lean_inc_ref(v___y_2518_);
lean_inc(v___y_2525_);
lean_inc_ref(v___y_2517_);
lean_inc(v___y_2532_);
lean_inc(v___y_2521_);
lean_inc_ref(v___y_2516_);
v___x_2540_ = lean_apply_12(v___y_2528_, v___y_2516_, v___y_2521_, v___y_2532_, v___y_2517_, v___y_2525_, v___y_2518_, v___y_2523_, v___y_2530_, v___y_2531_, v___y_2533_, v___y_2515_, lean_box(0));
if (lean_obj_tag(v___x_2540_) == 0)
{
lean_object* v_a_2541_; lean_object* v___x_2543_; uint8_t v_isShared_2544_; uint8_t v_isSharedCheck_2548_; 
v_a_2541_ = lean_ctor_get(v___x_2540_, 0);
v_isSharedCheck_2548_ = !lean_is_exclusive(v___x_2540_);
if (v_isSharedCheck_2548_ == 0)
{
v___x_2543_ = v___x_2540_;
v_isShared_2544_ = v_isSharedCheck_2548_;
goto v_resetjp_2542_;
}
else
{
lean_inc(v_a_2541_);
lean_dec(v___x_2540_);
v___x_2543_ = lean_box(0);
v_isShared_2544_ = v_isSharedCheck_2548_;
goto v_resetjp_2542_;
}
v_resetjp_2542_:
{
lean_object* v___x_2546_; 
if (v_isShared_2544_ == 0)
{
lean_ctor_set_tag(v___x_2543_, 1);
v___x_2546_ = v___x_2543_;
goto v_reusejp_2545_;
}
else
{
lean_object* v_reuseFailAlloc_2547_; 
v_reuseFailAlloc_2547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2547_, 0, v_a_2541_);
v___x_2546_ = v_reuseFailAlloc_2547_;
goto v_reusejp_2545_;
}
v_reusejp_2545_:
{
v___y_2481_ = v___y_2515_;
v___y_2482_ = v___y_2516_;
v___y_2483_ = v___x_2539_;
v___y_2484_ = v___y_2517_;
v___y_2485_ = v___y_2518_;
v___y_2486_ = v___y_2519_;
v___y_2487_ = v_a_2536_;
v___y_2488_ = v___y_2520_;
v___y_2489_ = v___y_2521_;
v___y_2490_ = v___y_2522_;
v___y_2491_ = v___y_2523_;
v___y_2492_ = v___y_2524_;
v___y_2493_ = v___y_2525_;
v___y_2494_ = v___y_2526_;
v___y_2495_ = v___y_2527_;
v___y_2496_ = v___y_2529_;
v___y_2497_ = v___y_2531_;
v___y_2498_ = v___y_2530_;
v___y_2499_ = v___y_2532_;
v___y_2500_ = v___y_2533_;
v___y_2501_ = v___y_2534_;
v_a_2502_ = v___x_2546_;
goto v___jp_2480_;
}
}
}
else
{
lean_object* v_a_2549_; lean_object* v___x_2551_; uint8_t v_isShared_2552_; uint8_t v_isSharedCheck_2556_; 
v_a_2549_ = lean_ctor_get(v___x_2540_, 0);
v_isSharedCheck_2556_ = !lean_is_exclusive(v___x_2540_);
if (v_isSharedCheck_2556_ == 0)
{
v___x_2551_ = v___x_2540_;
v_isShared_2552_ = v_isSharedCheck_2556_;
goto v_resetjp_2550_;
}
else
{
lean_inc(v_a_2549_);
lean_dec(v___x_2540_);
v___x_2551_ = lean_box(0);
v_isShared_2552_ = v_isSharedCheck_2556_;
goto v_resetjp_2550_;
}
v_resetjp_2550_:
{
lean_object* v___x_2554_; 
if (v_isShared_2552_ == 0)
{
lean_ctor_set_tag(v___x_2551_, 0);
v___x_2554_ = v___x_2551_;
goto v_reusejp_2553_;
}
else
{
lean_object* v_reuseFailAlloc_2555_; 
v_reuseFailAlloc_2555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2555_, 0, v_a_2549_);
v___x_2554_ = v_reuseFailAlloc_2555_;
goto v_reusejp_2553_;
}
v_reusejp_2553_:
{
v___y_2481_ = v___y_2515_;
v___y_2482_ = v___y_2516_;
v___y_2483_ = v___x_2539_;
v___y_2484_ = v___y_2517_;
v___y_2485_ = v___y_2518_;
v___y_2486_ = v___y_2519_;
v___y_2487_ = v_a_2536_;
v___y_2488_ = v___y_2520_;
v___y_2489_ = v___y_2521_;
v___y_2490_ = v___y_2522_;
v___y_2491_ = v___y_2523_;
v___y_2492_ = v___y_2524_;
v___y_2493_ = v___y_2525_;
v___y_2494_ = v___y_2526_;
v___y_2495_ = v___y_2527_;
v___y_2496_ = v___y_2529_;
v___y_2497_ = v___y_2531_;
v___y_2498_ = v___y_2530_;
v___y_2499_ = v___y_2532_;
v___y_2500_ = v___y_2533_;
v___y_2501_ = v___y_2534_;
v_a_2502_ = v___x_2554_;
goto v___jp_2480_;
}
}
}
}
else
{
lean_object* v___x_2557_; lean_object* v___x_2558_; 
v___x_2557_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2515_);
lean_inc_ref(v___y_2533_);
lean_inc(v___y_2531_);
lean_inc_ref(v___y_2530_);
lean_inc(v___y_2523_);
lean_inc_ref(v___y_2518_);
lean_inc(v___y_2525_);
lean_inc_ref(v___y_2517_);
lean_inc(v___y_2532_);
lean_inc(v___y_2521_);
lean_inc_ref(v___y_2516_);
v___x_2558_ = lean_apply_12(v___y_2528_, v___y_2516_, v___y_2521_, v___y_2532_, v___y_2517_, v___y_2525_, v___y_2518_, v___y_2523_, v___y_2530_, v___y_2531_, v___y_2533_, v___y_2515_, lean_box(0));
if (lean_obj_tag(v___x_2558_) == 0)
{
lean_object* v_a_2559_; lean_object* v___x_2561_; uint8_t v_isShared_2562_; uint8_t v_isSharedCheck_2566_; 
v_a_2559_ = lean_ctor_get(v___x_2558_, 0);
v_isSharedCheck_2566_ = !lean_is_exclusive(v___x_2558_);
if (v_isSharedCheck_2566_ == 0)
{
v___x_2561_ = v___x_2558_;
v_isShared_2562_ = v_isSharedCheck_2566_;
goto v_resetjp_2560_;
}
else
{
lean_inc(v_a_2559_);
lean_dec(v___x_2558_);
v___x_2561_ = lean_box(0);
v_isShared_2562_ = v_isSharedCheck_2566_;
goto v_resetjp_2560_;
}
v_resetjp_2560_:
{
lean_object* v___x_2564_; 
if (v_isShared_2562_ == 0)
{
lean_ctor_set_tag(v___x_2561_, 1);
v___x_2564_ = v___x_2561_;
goto v_reusejp_2563_;
}
else
{
lean_object* v_reuseFailAlloc_2565_; 
v_reuseFailAlloc_2565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2565_, 0, v_a_2559_);
v___x_2564_ = v_reuseFailAlloc_2565_;
goto v_reusejp_2563_;
}
v_reusejp_2563_:
{
v___y_2450_ = v___y_2515_;
v___y_2451_ = v___y_2516_;
v___y_2452_ = v___y_2517_;
v___y_2453_ = v___y_2518_;
v___y_2454_ = v___y_2519_;
v___y_2455_ = v_a_2536_;
v___y_2456_ = v___y_2520_;
v___y_2457_ = v___y_2521_;
v___y_2458_ = v___y_2522_;
v___y_2459_ = v___y_2523_;
v___y_2460_ = v___y_2524_;
v___y_2461_ = v___y_2525_;
v___y_2462_ = v___y_2526_;
v___y_2463_ = v___y_2527_;
v___y_2464_ = v___y_2529_;
v___y_2465_ = v___y_2531_;
v___y_2466_ = v___y_2530_;
v___y_2467_ = v___x_2557_;
v___y_2468_ = v___y_2532_;
v___y_2469_ = v___y_2533_;
v___y_2470_ = v___y_2534_;
v_a_2471_ = v___x_2564_;
goto v___jp_2449_;
}
}
}
else
{
lean_object* v_a_2567_; lean_object* v___x_2569_; uint8_t v_isShared_2570_; uint8_t v_isSharedCheck_2574_; 
v_a_2567_ = lean_ctor_get(v___x_2558_, 0);
v_isSharedCheck_2574_ = !lean_is_exclusive(v___x_2558_);
if (v_isSharedCheck_2574_ == 0)
{
v___x_2569_ = v___x_2558_;
v_isShared_2570_ = v_isSharedCheck_2574_;
goto v_resetjp_2568_;
}
else
{
lean_inc(v_a_2567_);
lean_dec(v___x_2558_);
v___x_2569_ = lean_box(0);
v_isShared_2570_ = v_isSharedCheck_2574_;
goto v_resetjp_2568_;
}
v_resetjp_2568_:
{
lean_object* v___x_2572_; 
if (v_isShared_2570_ == 0)
{
lean_ctor_set_tag(v___x_2569_, 0);
v___x_2572_ = v___x_2569_;
goto v_reusejp_2571_;
}
else
{
lean_object* v_reuseFailAlloc_2573_; 
v_reuseFailAlloc_2573_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2573_, 0, v_a_2567_);
v___x_2572_ = v_reuseFailAlloc_2573_;
goto v_reusejp_2571_;
}
v_reusejp_2571_:
{
v___y_2450_ = v___y_2515_;
v___y_2451_ = v___y_2516_;
v___y_2452_ = v___y_2517_;
v___y_2453_ = v___y_2518_;
v___y_2454_ = v___y_2519_;
v___y_2455_ = v_a_2536_;
v___y_2456_ = v___y_2520_;
v___y_2457_ = v___y_2521_;
v___y_2458_ = v___y_2522_;
v___y_2459_ = v___y_2523_;
v___y_2460_ = v___y_2524_;
v___y_2461_ = v___y_2525_;
v___y_2462_ = v___y_2526_;
v___y_2463_ = v___y_2527_;
v___y_2464_ = v___y_2529_;
v___y_2465_ = v___y_2531_;
v___y_2466_ = v___y_2530_;
v___y_2467_ = v___x_2557_;
v___y_2468_ = v___y_2532_;
v___y_2469_ = v___y_2533_;
v___y_2470_ = v___y_2534_;
v_a_2471_ = v___x_2572_;
goto v___jp_2449_;
}
}
}
}
}
v___jp_2575_:
{
if (v_enums_2578_ == 0)
{
v___y_2392_ = v___y_2576_;
v_fixedInt_2393_ = v_fixedInt_2577_;
v___y_2394_ = v___y_2579_;
v___y_2395_ = v___y_2580_;
v___y_2396_ = v___y_2581_;
v___y_2397_ = v___y_2582_;
v___y_2398_ = v___y_2583_;
v___y_2399_ = v___y_2584_;
v___y_2400_ = v___y_2585_;
v___y_2401_ = v___y_2586_;
v___y_2402_ = v___y_2587_;
v___y_2403_ = v___y_2588_;
v___y_2404_ = v___y_2589_;
v___y_2405_ = v___y_2590_;
goto v___jp_2391_;
}
else
{
lean_object* v___x_2591_; lean_object* v_toCold_2592_; lean_object* v_options_2593_; uint8_t v_hasTrace_2594_; 
v___x_2591_ = l_Lean_Meta_Tactic_BVDecide_Normalize_enumsPass;
v_toCold_2592_ = lean_ctor_get(v___y_2589_, 0);
v_options_2593_ = lean_ctor_get(v_toCold_2592_, 2);
v_hasTrace_2594_ = lean_ctor_get_uint8(v_options_2593_, sizeof(void*)*1);
if (v_hasTrace_2594_ == 0)
{
lean_object* v_run_x27_2595_; lean_object* v___x_2596_; 
v_run_x27_2595_ = lean_ctor_get(v___x_2591_, 1);
lean_inc_ref(v_run_x27_2595_);
lean_inc(v___y_2590_);
lean_inc_ref(v___y_2589_);
lean_inc(v___y_2588_);
lean_inc_ref(v___y_2587_);
lean_inc(v___y_2586_);
lean_inc_ref(v___y_2585_);
lean_inc(v___y_2584_);
lean_inc_ref(v___y_2583_);
lean_inc(v___y_2582_);
lean_inc(v___y_2581_);
lean_inc_ref(v___y_2580_);
v___x_2596_ = lean_apply_12(v_run_x27_2595_, v___y_2580_, v___y_2581_, v___y_2582_, v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, lean_box(0));
v___y_2424_ = v___y_2580_;
v___y_2425_ = v___y_2590_;
v___y_2426_ = v___y_2583_;
v___y_2427_ = v___y_2585_;
v___y_2428_ = v___y_2581_;
v___y_2429_ = v___y_2579_;
v___y_2430_ = v___y_2586_;
v___y_2431_ = v___y_2584_;
v___y_2432_ = v___y_2576_;
v___y_2433_ = v___y_2587_;
v___y_2434_ = v___y_2588_;
v___y_2435_ = v___y_2582_;
v___y_2436_ = v___y_2589_;
v___y_2437_ = v___x_2596_;
goto v___jp_2423_;
}
else
{
lean_object* v_name_2597_; lean_object* v_run_x27_2598_; lean_object* v_inheritedTraceOptions_2599_; lean_object* v___f_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; uint8_t v___x_2604_; 
v_name_2597_ = lean_ctor_get(v___x_2591_, 0);
v_run_x27_2598_ = lean_ctor_get(v___x_2591_, 1);
v_inheritedTraceOptions_2599_ = lean_ctor_get(v_toCold_2592_, 11);
lean_inc(v_name_2597_);
v___f_2600_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2600_, 0, v_name_2597_);
v___x_2601_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2602_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_2603_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2604_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2599_, v_options_2593_, v___x_2603_);
if (v___x_2604_ == 0)
{
lean_object* v___x_2605_; uint8_t v___x_2606_; 
v___x_2605_ = l_Lean_trace_profiler;
v___x_2606_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2593_, v___x_2605_);
if (v___x_2606_ == 0)
{
lean_object* v___x_2607_; 
lean_dec_ref(v___f_2600_);
lean_inc_ref(v_run_x27_2598_);
lean_inc(v___y_2590_);
lean_inc_ref(v___y_2589_);
lean_inc(v___y_2588_);
lean_inc_ref(v___y_2587_);
lean_inc(v___y_2586_);
lean_inc_ref(v___y_2585_);
lean_inc(v___y_2584_);
lean_inc_ref(v___y_2583_);
lean_inc(v___y_2582_);
lean_inc(v___y_2581_);
lean_inc_ref(v___y_2580_);
v___x_2607_ = lean_apply_12(v_run_x27_2598_, v___y_2580_, v___y_2581_, v___y_2582_, v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, lean_box(0));
v___y_2424_ = v___y_2580_;
v___y_2425_ = v___y_2590_;
v___y_2426_ = v___y_2583_;
v___y_2427_ = v___y_2585_;
v___y_2428_ = v___y_2581_;
v___y_2429_ = v___y_2579_;
v___y_2430_ = v___y_2586_;
v___y_2431_ = v___y_2584_;
v___y_2432_ = v___y_2576_;
v___y_2433_ = v___y_2587_;
v___y_2434_ = v___y_2588_;
v___y_2435_ = v___y_2582_;
v___y_2436_ = v___y_2589_;
v___y_2437_ = v___x_2607_;
goto v___jp_2423_;
}
else
{
lean_inc_ref(v_run_x27_2598_);
v___y_2515_ = v___y_2590_;
v___y_2516_ = v___y_2580_;
v___y_2517_ = v___y_2583_;
v___y_2518_ = v___y_2585_;
v___y_2519_ = v___x_2602_;
v___y_2520_ = v_options_2593_;
v___y_2521_ = v___y_2581_;
v___y_2522_ = v___y_2579_;
v___y_2523_ = v___y_2586_;
v___y_2524_ = v_hasTrace_2594_;
v___y_2525_ = v___y_2584_;
v___y_2526_ = v___y_2576_;
v___y_2527_ = v___f_2600_;
v___y_2528_ = v_run_x27_2598_;
v___y_2529_ = v___x_2604_;
v___y_2530_ = v___y_2587_;
v___y_2531_ = v___y_2588_;
v___y_2532_ = v___y_2582_;
v___y_2533_ = v___y_2589_;
v___y_2534_ = v___x_2601_;
goto v___jp_2514_;
}
}
else
{
lean_inc_ref(v_run_x27_2598_);
v___y_2515_ = v___y_2590_;
v___y_2516_ = v___y_2580_;
v___y_2517_ = v___y_2583_;
v___y_2518_ = v___y_2585_;
v___y_2519_ = v___x_2602_;
v___y_2520_ = v_options_2593_;
v___y_2521_ = v___y_2581_;
v___y_2522_ = v___y_2579_;
v___y_2523_ = v___y_2586_;
v___y_2524_ = v_hasTrace_2594_;
v___y_2525_ = v___y_2584_;
v___y_2526_ = v___y_2576_;
v___y_2527_ = v___f_2600_;
v___y_2528_ = v_run_x27_2598_;
v___y_2529_ = v___x_2604_;
v___y_2530_ = v___y_2587_;
v___y_2531_ = v___y_2588_;
v___y_2532_ = v___y_2582_;
v___y_2533_ = v___y_2589_;
v___y_2534_ = v___x_2601_;
goto v___jp_2514_;
}
}
}
}
v___jp_2608_:
{
if (lean_obj_tag(v___y_2622_) == 0)
{
lean_object* v_a_2623_; lean_object* v___x_2625_; uint8_t v_isShared_2626_; uint8_t v_isSharedCheck_2634_; 
v_a_2623_ = lean_ctor_get(v___y_2622_, 0);
v_isSharedCheck_2634_ = !lean_is_exclusive(v___y_2622_);
if (v_isSharedCheck_2634_ == 0)
{
v___x_2625_ = v___y_2622_;
v_isShared_2626_ = v_isSharedCheck_2634_;
goto v_resetjp_2624_;
}
else
{
lean_inc(v_a_2623_);
lean_dec(v___y_2622_);
v___x_2625_ = lean_box(0);
v_isShared_2626_ = v_isSharedCheck_2634_;
goto v_resetjp_2624_;
}
v_resetjp_2624_:
{
uint8_t v___x_2627_; 
v___x_2627_ = lean_unbox(v_a_2623_);
lean_dec(v_a_2623_);
if (v___x_2627_ == 0)
{
uint8_t v_fixedInt_2628_; uint8_t v_enums_2629_; 
lean_del_object(v___x_2625_);
v_fixedInt_2628_ = lean_ctor_get_uint8(v___y_2616_, sizeof(void*)*3 + 6);
v_enums_2629_ = lean_ctor_get_uint8(v___y_2616_, sizeof(void*)*3 + 7);
v___y_2576_ = v___y_2616_;
v_fixedInt_2577_ = v_fixedInt_2628_;
v_enums_2578_ = v_enums_2629_;
v___y_2579_ = v___y_2615_;
v___y_2580_ = v___y_2609_;
v___y_2581_ = v___y_2617_;
v___y_2582_ = v___y_2612_;
v___y_2583_ = v___y_2611_;
v___y_2584_ = v___y_2610_;
v___y_2585_ = v___y_2613_;
v___y_2586_ = v___y_2619_;
v___y_2587_ = v___y_2620_;
v___y_2588_ = v___y_2618_;
v___y_2589_ = v___y_2621_;
v___y_2590_ = v___y_2614_;
goto v___jp_2575_;
}
else
{
lean_object* v___x_2630_; lean_object* v___x_2632_; 
v___x_2630_ = lean_box(v___y_2615_);
if (v_isShared_2626_ == 0)
{
lean_ctor_set(v___x_2625_, 0, v___x_2630_);
v___x_2632_ = v___x_2625_;
goto v_reusejp_2631_;
}
else
{
lean_object* v_reuseFailAlloc_2633_; 
v_reuseFailAlloc_2633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2633_, 0, v___x_2630_);
v___x_2632_ = v_reuseFailAlloc_2633_;
goto v_reusejp_2631_;
}
v_reusejp_2631_:
{
return v___x_2632_;
}
}
}
}
else
{
return v___y_2622_;
}
}
v___jp_2635_:
{
lean_object* v___x_2658_; double v___x_2659_; double v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; 
v___x_2658_ = lean_io_get_num_heartbeats();
v___x_2659_ = lean_float_of_nat(v___y_2656_);
v___x_2660_ = lean_float_of_nat(v___x_2658_);
v___x_2661_ = lean_box_float(v___x_2659_);
v___x_2662_ = lean_box_float(v___x_2660_);
v___x_2663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2663_, 0, v___x_2661_);
lean_ctor_set(v___x_2663_, 1, v___x_2662_);
v___x_2664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2664_, 0, v_a_2657_);
lean_ctor_set(v___x_2664_, 1, v___x_2663_);
lean_inc_ref(v___y_2642_);
lean_inc(v___y_2638_);
v___x_2665_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2638_, v___y_2639_, v___y_2642_, v___y_2643_, v___y_2640_, v___y_2647_, v___y_2650_, v___x_2664_, v___y_2636_, v___y_2652_, v___y_2644_, v___y_2641_, v___y_2637_, v___y_2646_, v___y_2653_, v___y_2654_, v___y_2651_, v___y_2655_, v___y_2645_);
v___y_2609_ = v___y_2636_;
v___y_2610_ = v___y_2637_;
v___y_2611_ = v___y_2641_;
v___y_2612_ = v___y_2644_;
v___y_2613_ = v___y_2646_;
v___y_2614_ = v___y_2645_;
v___y_2615_ = v___y_2648_;
v___y_2616_ = v___y_2649_;
v___y_2617_ = v___y_2652_;
v___y_2618_ = v___y_2651_;
v___y_2619_ = v___y_2653_;
v___y_2620_ = v___y_2654_;
v___y_2621_ = v___y_2655_;
v___y_2622_ = v___x_2665_;
goto v___jp_2608_;
}
v___jp_2666_:
{
lean_object* v___x_2689_; double v___x_2690_; double v___x_2691_; double v___x_2692_; double v___x_2693_; double v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; 
v___x_2689_ = lean_io_mono_nanos_now();
v___x_2690_ = lean_float_of_nat(v___y_2673_);
v___x_2691_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_2692_ = lean_float_div(v___x_2690_, v___x_2691_);
v___x_2693_ = lean_float_of_nat(v___x_2689_);
v___x_2694_ = lean_float_div(v___x_2693_, v___x_2691_);
v___x_2695_ = lean_box_float(v___x_2692_);
v___x_2696_ = lean_box_float(v___x_2694_);
v___x_2697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2697_, 0, v___x_2695_);
lean_ctor_set(v___x_2697_, 1, v___x_2696_);
v___x_2698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2698_, 0, v_a_2688_);
lean_ctor_set(v___x_2698_, 1, v___x_2697_);
lean_inc_ref(v___y_2674_);
lean_inc(v___y_2669_);
v___x_2699_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2669_, v___y_2670_, v___y_2674_, v___y_2675_, v___y_2671_, v___y_2679_, v___y_2682_, v___x_2698_, v___y_2667_, v___y_2684_, v___y_2676_, v___y_2672_, v___y_2668_, v___y_2678_, v___y_2685_, v___y_2686_, v___y_2683_, v___y_2687_, v___y_2677_);
v___y_2609_ = v___y_2667_;
v___y_2610_ = v___y_2668_;
v___y_2611_ = v___y_2672_;
v___y_2612_ = v___y_2676_;
v___y_2613_ = v___y_2678_;
v___y_2614_ = v___y_2677_;
v___y_2615_ = v___y_2680_;
v___y_2616_ = v___y_2681_;
v___y_2617_ = v___y_2684_;
v___y_2618_ = v___y_2683_;
v___y_2619_ = v___y_2685_;
v___y_2620_ = v___y_2686_;
v___y_2621_ = v___y_2687_;
v___y_2622_ = v___x_2699_;
goto v___jp_2608_;
}
v___jp_2700_:
{
lean_object* v___x_2721_; lean_object* v_a_2722_; lean_object* v___x_2723_; uint8_t v___x_2724_; 
v___x_2721_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2710_);
v_a_2722_ = lean_ctor_get(v___x_2721_, 0);
lean_inc(v_a_2722_);
lean_dec_ref(v___x_2721_);
v___x_2723_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2724_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2708_, v___x_2723_);
if (v___x_2724_ == 0)
{
lean_object* v___x_2725_; lean_object* v___x_2726_; 
v___x_2725_ = lean_io_mono_nanos_now();
lean_inc(v___y_2710_);
lean_inc_ref(v___y_2720_);
lean_inc(v___y_2717_);
lean_inc_ref(v___y_2719_);
lean_inc(v___y_2718_);
lean_inc_ref(v___y_2711_);
lean_inc(v___y_2702_);
lean_inc_ref(v___y_2706_);
lean_inc(v___y_2709_);
lean_inc(v___y_2716_);
lean_inc_ref(v___y_2701_);
v___x_2726_ = lean_apply_12(v___y_2713_, v___y_2701_, v___y_2716_, v___y_2709_, v___y_2706_, v___y_2702_, v___y_2711_, v___y_2718_, v___y_2719_, v___y_2717_, v___y_2720_, v___y_2710_, lean_box(0));
if (lean_obj_tag(v___x_2726_) == 0)
{
lean_object* v_a_2727_; lean_object* v___x_2729_; uint8_t v_isShared_2730_; uint8_t v_isSharedCheck_2734_; 
v_a_2727_ = lean_ctor_get(v___x_2726_, 0);
v_isSharedCheck_2734_ = !lean_is_exclusive(v___x_2726_);
if (v_isSharedCheck_2734_ == 0)
{
v___x_2729_ = v___x_2726_;
v_isShared_2730_ = v_isSharedCheck_2734_;
goto v_resetjp_2728_;
}
else
{
lean_inc(v_a_2727_);
lean_dec(v___x_2726_);
v___x_2729_ = lean_box(0);
v_isShared_2730_ = v_isSharedCheck_2734_;
goto v_resetjp_2728_;
}
v_resetjp_2728_:
{
lean_object* v___x_2732_; 
if (v_isShared_2730_ == 0)
{
lean_ctor_set_tag(v___x_2729_, 1);
v___x_2732_ = v___x_2729_;
goto v_reusejp_2731_;
}
else
{
lean_object* v_reuseFailAlloc_2733_; 
v_reuseFailAlloc_2733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2733_, 0, v_a_2727_);
v___x_2732_ = v_reuseFailAlloc_2733_;
goto v_reusejp_2731_;
}
v_reusejp_2731_:
{
v___y_2667_ = v___y_2701_;
v___y_2668_ = v___y_2702_;
v___y_2669_ = v___y_2703_;
v___y_2670_ = v___y_2704_;
v___y_2671_ = v___y_2705_;
v___y_2672_ = v___y_2706_;
v___y_2673_ = v___x_2725_;
v___y_2674_ = v___y_2707_;
v___y_2675_ = v___y_2708_;
v___y_2676_ = v___y_2709_;
v___y_2677_ = v___y_2710_;
v___y_2678_ = v___y_2711_;
v___y_2679_ = v_a_2722_;
v___y_2680_ = v___y_2712_;
v___y_2681_ = v___y_2715_;
v___y_2682_ = v___y_2714_;
v___y_2683_ = v___y_2717_;
v___y_2684_ = v___y_2716_;
v___y_2685_ = v___y_2718_;
v___y_2686_ = v___y_2719_;
v___y_2687_ = v___y_2720_;
v_a_2688_ = v___x_2732_;
goto v___jp_2666_;
}
}
}
else
{
lean_object* v_a_2735_; lean_object* v___x_2737_; uint8_t v_isShared_2738_; uint8_t v_isSharedCheck_2742_; 
v_a_2735_ = lean_ctor_get(v___x_2726_, 0);
v_isSharedCheck_2742_ = !lean_is_exclusive(v___x_2726_);
if (v_isSharedCheck_2742_ == 0)
{
v___x_2737_ = v___x_2726_;
v_isShared_2738_ = v_isSharedCheck_2742_;
goto v_resetjp_2736_;
}
else
{
lean_inc(v_a_2735_);
lean_dec(v___x_2726_);
v___x_2737_ = lean_box(0);
v_isShared_2738_ = v_isSharedCheck_2742_;
goto v_resetjp_2736_;
}
v_resetjp_2736_:
{
lean_object* v___x_2740_; 
if (v_isShared_2738_ == 0)
{
lean_ctor_set_tag(v___x_2737_, 0);
v___x_2740_ = v___x_2737_;
goto v_reusejp_2739_;
}
else
{
lean_object* v_reuseFailAlloc_2741_; 
v_reuseFailAlloc_2741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2741_, 0, v_a_2735_);
v___x_2740_ = v_reuseFailAlloc_2741_;
goto v_reusejp_2739_;
}
v_reusejp_2739_:
{
v___y_2667_ = v___y_2701_;
v___y_2668_ = v___y_2702_;
v___y_2669_ = v___y_2703_;
v___y_2670_ = v___y_2704_;
v___y_2671_ = v___y_2705_;
v___y_2672_ = v___y_2706_;
v___y_2673_ = v___x_2725_;
v___y_2674_ = v___y_2707_;
v___y_2675_ = v___y_2708_;
v___y_2676_ = v___y_2709_;
v___y_2677_ = v___y_2710_;
v___y_2678_ = v___y_2711_;
v___y_2679_ = v_a_2722_;
v___y_2680_ = v___y_2712_;
v___y_2681_ = v___y_2715_;
v___y_2682_ = v___y_2714_;
v___y_2683_ = v___y_2717_;
v___y_2684_ = v___y_2716_;
v___y_2685_ = v___y_2718_;
v___y_2686_ = v___y_2719_;
v___y_2687_ = v___y_2720_;
v_a_2688_ = v___x_2740_;
goto v___jp_2666_;
}
}
}
}
else
{
lean_object* v___x_2743_; lean_object* v___x_2744_; 
v___x_2743_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2710_);
lean_inc_ref(v___y_2720_);
lean_inc(v___y_2717_);
lean_inc_ref(v___y_2719_);
lean_inc(v___y_2718_);
lean_inc_ref(v___y_2711_);
lean_inc(v___y_2702_);
lean_inc_ref(v___y_2706_);
lean_inc(v___y_2709_);
lean_inc(v___y_2716_);
lean_inc_ref(v___y_2701_);
v___x_2744_ = lean_apply_12(v___y_2713_, v___y_2701_, v___y_2716_, v___y_2709_, v___y_2706_, v___y_2702_, v___y_2711_, v___y_2718_, v___y_2719_, v___y_2717_, v___y_2720_, v___y_2710_, lean_box(0));
if (lean_obj_tag(v___x_2744_) == 0)
{
lean_object* v_a_2745_; lean_object* v___x_2747_; uint8_t v_isShared_2748_; uint8_t v_isSharedCheck_2752_; 
v_a_2745_ = lean_ctor_get(v___x_2744_, 0);
v_isSharedCheck_2752_ = !lean_is_exclusive(v___x_2744_);
if (v_isSharedCheck_2752_ == 0)
{
v___x_2747_ = v___x_2744_;
v_isShared_2748_ = v_isSharedCheck_2752_;
goto v_resetjp_2746_;
}
else
{
lean_inc(v_a_2745_);
lean_dec(v___x_2744_);
v___x_2747_ = lean_box(0);
v_isShared_2748_ = v_isSharedCheck_2752_;
goto v_resetjp_2746_;
}
v_resetjp_2746_:
{
lean_object* v___x_2750_; 
if (v_isShared_2748_ == 0)
{
lean_ctor_set_tag(v___x_2747_, 1);
v___x_2750_ = v___x_2747_;
goto v_reusejp_2749_;
}
else
{
lean_object* v_reuseFailAlloc_2751_; 
v_reuseFailAlloc_2751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2751_, 0, v_a_2745_);
v___x_2750_ = v_reuseFailAlloc_2751_;
goto v_reusejp_2749_;
}
v_reusejp_2749_:
{
v___y_2636_ = v___y_2701_;
v___y_2637_ = v___y_2702_;
v___y_2638_ = v___y_2703_;
v___y_2639_ = v___y_2704_;
v___y_2640_ = v___y_2705_;
v___y_2641_ = v___y_2706_;
v___y_2642_ = v___y_2707_;
v___y_2643_ = v___y_2708_;
v___y_2644_ = v___y_2709_;
v___y_2645_ = v___y_2710_;
v___y_2646_ = v___y_2711_;
v___y_2647_ = v_a_2722_;
v___y_2648_ = v___y_2712_;
v___y_2649_ = v___y_2715_;
v___y_2650_ = v___y_2714_;
v___y_2651_ = v___y_2717_;
v___y_2652_ = v___y_2716_;
v___y_2653_ = v___y_2718_;
v___y_2654_ = v___y_2719_;
v___y_2655_ = v___y_2720_;
v___y_2656_ = v___x_2743_;
v_a_2657_ = v___x_2750_;
goto v___jp_2635_;
}
}
}
else
{
lean_object* v_a_2753_; lean_object* v___x_2755_; uint8_t v_isShared_2756_; uint8_t v_isSharedCheck_2760_; 
v_a_2753_ = lean_ctor_get(v___x_2744_, 0);
v_isSharedCheck_2760_ = !lean_is_exclusive(v___x_2744_);
if (v_isSharedCheck_2760_ == 0)
{
v___x_2755_ = v___x_2744_;
v_isShared_2756_ = v_isSharedCheck_2760_;
goto v_resetjp_2754_;
}
else
{
lean_inc(v_a_2753_);
lean_dec(v___x_2744_);
v___x_2755_ = lean_box(0);
v_isShared_2756_ = v_isSharedCheck_2760_;
goto v_resetjp_2754_;
}
v_resetjp_2754_:
{
lean_object* v___x_2758_; 
if (v_isShared_2756_ == 0)
{
lean_ctor_set_tag(v___x_2755_, 0);
v___x_2758_ = v___x_2755_;
goto v_reusejp_2757_;
}
else
{
lean_object* v_reuseFailAlloc_2759_; 
v_reuseFailAlloc_2759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2759_, 0, v_a_2753_);
v___x_2758_ = v_reuseFailAlloc_2759_;
goto v_reusejp_2757_;
}
v_reusejp_2757_:
{
v___y_2636_ = v___y_2701_;
v___y_2637_ = v___y_2702_;
v___y_2638_ = v___y_2703_;
v___y_2639_ = v___y_2704_;
v___y_2640_ = v___y_2705_;
v___y_2641_ = v___y_2706_;
v___y_2642_ = v___y_2707_;
v___y_2643_ = v___y_2708_;
v___y_2644_ = v___y_2709_;
v___y_2645_ = v___y_2710_;
v___y_2646_ = v___y_2711_;
v___y_2647_ = v_a_2722_;
v___y_2648_ = v___y_2712_;
v___y_2649_ = v___y_2715_;
v___y_2650_ = v___y_2714_;
v___y_2651_ = v___y_2717_;
v___y_2652_ = v___y_2716_;
v___y_2653_ = v___y_2718_;
v___y_2654_ = v___y_2719_;
v___y_2655_ = v___y_2720_;
v___y_2656_ = v___x_2743_;
v_a_2657_ = v___x_2758_;
goto v___jp_2635_;
}
}
}
}
}
v___jp_2761_:
{
if (v_structures_2763_ == 0)
{
v___y_2576_ = v___y_2762_;
v_fixedInt_2577_ = v_fixedInt_2764_;
v_enums_2578_ = v_enums_2765_;
v___y_2579_ = v___y_2766_;
v___y_2580_ = v___y_2767_;
v___y_2581_ = v___y_2768_;
v___y_2582_ = v___y_2769_;
v___y_2583_ = v___y_2770_;
v___y_2584_ = v___y_2771_;
v___y_2585_ = v___y_2772_;
v___y_2586_ = v___y_2773_;
v___y_2587_ = v___y_2774_;
v___y_2588_ = v___y_2775_;
v___y_2589_ = v___y_2776_;
v___y_2590_ = v___y_2777_;
goto v___jp_2575_;
}
else
{
lean_object* v___x_2778_; lean_object* v_toCold_2779_; lean_object* v_options_2780_; uint8_t v_hasTrace_2781_; 
v___x_2778_ = l_Lean_Meta_Tactic_BVDecide_Normalize_structuresPass;
v_toCold_2779_ = lean_ctor_get(v___y_2776_, 0);
v_options_2780_ = lean_ctor_get(v_toCold_2779_, 2);
v_hasTrace_2781_ = lean_ctor_get_uint8(v_options_2780_, sizeof(void*)*1);
if (v_hasTrace_2781_ == 0)
{
lean_object* v_run_x27_2782_; lean_object* v___x_2783_; 
v_run_x27_2782_ = lean_ctor_get(v___x_2778_, 1);
lean_inc_ref(v_run_x27_2782_);
lean_inc(v___y_2777_);
lean_inc_ref(v___y_2776_);
lean_inc(v___y_2775_);
lean_inc_ref(v___y_2774_);
lean_inc(v___y_2773_);
lean_inc_ref(v___y_2772_);
lean_inc(v___y_2771_);
lean_inc_ref(v___y_2770_);
lean_inc(v___y_2769_);
lean_inc(v___y_2768_);
lean_inc_ref(v___y_2767_);
v___x_2783_ = lean_apply_12(v_run_x27_2782_, v___y_2767_, v___y_2768_, v___y_2769_, v___y_2770_, v___y_2771_, v___y_2772_, v___y_2773_, v___y_2774_, v___y_2775_, v___y_2776_, v___y_2777_, lean_box(0));
v___y_2609_ = v___y_2767_;
v___y_2610_ = v___y_2771_;
v___y_2611_ = v___y_2770_;
v___y_2612_ = v___y_2769_;
v___y_2613_ = v___y_2772_;
v___y_2614_ = v___y_2777_;
v___y_2615_ = v___y_2766_;
v___y_2616_ = v___y_2762_;
v___y_2617_ = v___y_2768_;
v___y_2618_ = v___y_2775_;
v___y_2619_ = v___y_2773_;
v___y_2620_ = v___y_2774_;
v___y_2621_ = v___y_2776_;
v___y_2622_ = v___x_2783_;
goto v___jp_2608_;
}
else
{
lean_object* v_name_2784_; lean_object* v_run_x27_2785_; lean_object* v_inheritedTraceOptions_2786_; lean_object* v___f_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; uint8_t v___x_2791_; 
v_name_2784_ = lean_ctor_get(v___x_2778_, 0);
v_run_x27_2785_ = lean_ctor_get(v___x_2778_, 1);
v_inheritedTraceOptions_2786_ = lean_ctor_get(v_toCold_2779_, 11);
lean_inc(v_name_2784_);
v___f_2787_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2787_, 0, v_name_2784_);
v___x_2788_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2789_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_2790_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2791_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2786_, v_options_2780_, v___x_2790_);
if (v___x_2791_ == 0)
{
lean_object* v___x_2792_; uint8_t v___x_2793_; 
v___x_2792_ = l_Lean_trace_profiler;
v___x_2793_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2780_, v___x_2792_);
if (v___x_2793_ == 0)
{
lean_object* v___x_2794_; 
lean_dec_ref(v___f_2787_);
lean_inc_ref(v_run_x27_2785_);
lean_inc(v___y_2777_);
lean_inc_ref(v___y_2776_);
lean_inc(v___y_2775_);
lean_inc_ref(v___y_2774_);
lean_inc(v___y_2773_);
lean_inc_ref(v___y_2772_);
lean_inc(v___y_2771_);
lean_inc_ref(v___y_2770_);
lean_inc(v___y_2769_);
lean_inc(v___y_2768_);
lean_inc_ref(v___y_2767_);
v___x_2794_ = lean_apply_12(v_run_x27_2785_, v___y_2767_, v___y_2768_, v___y_2769_, v___y_2770_, v___y_2771_, v___y_2772_, v___y_2773_, v___y_2774_, v___y_2775_, v___y_2776_, v___y_2777_, lean_box(0));
v___y_2609_ = v___y_2767_;
v___y_2610_ = v___y_2771_;
v___y_2611_ = v___y_2770_;
v___y_2612_ = v___y_2769_;
v___y_2613_ = v___y_2772_;
v___y_2614_ = v___y_2777_;
v___y_2615_ = v___y_2766_;
v___y_2616_ = v___y_2762_;
v___y_2617_ = v___y_2768_;
v___y_2618_ = v___y_2775_;
v___y_2619_ = v___y_2773_;
v___y_2620_ = v___y_2774_;
v___y_2621_ = v___y_2776_;
v___y_2622_ = v___x_2794_;
goto v___jp_2608_;
}
else
{
lean_inc_ref(v_run_x27_2785_);
v___y_2701_ = v___y_2767_;
v___y_2702_ = v___y_2771_;
v___y_2703_ = v___x_2788_;
v___y_2704_ = v_hasTrace_2781_;
v___y_2705_ = v___x_2791_;
v___y_2706_ = v___y_2770_;
v___y_2707_ = v___x_2789_;
v___y_2708_ = v_options_2780_;
v___y_2709_ = v___y_2769_;
v___y_2710_ = v___y_2777_;
v___y_2711_ = v___y_2772_;
v___y_2712_ = v___y_2766_;
v___y_2713_ = v_run_x27_2785_;
v___y_2714_ = v___f_2787_;
v___y_2715_ = v___y_2762_;
v___y_2716_ = v___y_2768_;
v___y_2717_ = v___y_2775_;
v___y_2718_ = v___y_2773_;
v___y_2719_ = v___y_2774_;
v___y_2720_ = v___y_2776_;
goto v___jp_2700_;
}
}
else
{
lean_inc_ref(v_run_x27_2785_);
v___y_2701_ = v___y_2767_;
v___y_2702_ = v___y_2771_;
v___y_2703_ = v___x_2788_;
v___y_2704_ = v_hasTrace_2781_;
v___y_2705_ = v___x_2791_;
v___y_2706_ = v___y_2770_;
v___y_2707_ = v___x_2789_;
v___y_2708_ = v_options_2780_;
v___y_2709_ = v___y_2769_;
v___y_2710_ = v___y_2777_;
v___y_2711_ = v___y_2772_;
v___y_2712_ = v___y_2766_;
v___y_2713_ = v_run_x27_2785_;
v___y_2714_ = v___f_2787_;
v___y_2715_ = v___y_2762_;
v___y_2716_ = v___y_2768_;
v___y_2717_ = v___y_2775_;
v___y_2718_ = v___y_2773_;
v___y_2719_ = v___y_2774_;
v___y_2720_ = v___y_2776_;
goto v___jp_2700_;
}
}
}
}
v___jp_2795_:
{
if (lean_obj_tag(v___y_2809_) == 0)
{
lean_object* v_a_2810_; lean_object* v___x_2812_; uint8_t v_isShared_2813_; uint8_t v_isSharedCheck_2822_; 
v_a_2810_ = lean_ctor_get(v___y_2809_, 0);
v_isSharedCheck_2822_ = !lean_is_exclusive(v___y_2809_);
if (v_isSharedCheck_2822_ == 0)
{
v___x_2812_ = v___y_2809_;
v_isShared_2813_ = v_isSharedCheck_2822_;
goto v_resetjp_2811_;
}
else
{
lean_inc(v_a_2810_);
lean_dec(v___y_2809_);
v___x_2812_ = lean_box(0);
v_isShared_2813_ = v_isSharedCheck_2822_;
goto v_resetjp_2811_;
}
v_resetjp_2811_:
{
uint8_t v___x_2814_; 
v___x_2814_ = lean_unbox(v_a_2810_);
lean_dec(v_a_2810_);
if (v___x_2814_ == 0)
{
uint8_t v_structures_2815_; uint8_t v_fixedInt_2816_; uint8_t v_enums_2817_; 
lean_del_object(v___x_2812_);
v_structures_2815_ = lean_ctor_get_uint8(v___y_2803_, sizeof(void*)*3 + 5);
v_fixedInt_2816_ = lean_ctor_get_uint8(v___y_2803_, sizeof(void*)*3 + 6);
v_enums_2817_ = lean_ctor_get_uint8(v___y_2803_, sizeof(void*)*3 + 7);
v___y_2762_ = v___y_2803_;
v_structures_2763_ = v_structures_2815_;
v_fixedInt_2764_ = v_fixedInt_2816_;
v_enums_2765_ = v_enums_2817_;
v___y_2766_ = v___y_2801_;
v___y_2767_ = v___y_2798_;
v___y_2768_ = v___y_2805_;
v___y_2769_ = v___y_2804_;
v___y_2770_ = v___y_2808_;
v___y_2771_ = v___y_2796_;
v___y_2772_ = v___y_2800_;
v___y_2773_ = v___y_2807_;
v___y_2774_ = v___y_2806_;
v___y_2775_ = v___y_2799_;
v___y_2776_ = v___y_2802_;
v___y_2777_ = v___y_2797_;
goto v___jp_2761_;
}
else
{
lean_object* v___x_2818_; lean_object* v___x_2820_; 
v___x_2818_ = lean_box(v___y_2801_);
if (v_isShared_2813_ == 0)
{
lean_ctor_set(v___x_2812_, 0, v___x_2818_);
v___x_2820_ = v___x_2812_;
goto v_reusejp_2819_;
}
else
{
lean_object* v_reuseFailAlloc_2821_; 
v_reuseFailAlloc_2821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2821_, 0, v___x_2818_);
v___x_2820_ = v_reuseFailAlloc_2821_;
goto v_reusejp_2819_;
}
v_reusejp_2819_:
{
return v___x_2820_;
}
}
}
}
else
{
return v___y_2809_;
}
}
v___jp_2823_:
{
lean_object* v___x_2846_; double v___x_2847_; double v___x_2848_; double v___x_2849_; double v___x_2850_; double v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; 
v___x_2846_ = lean_io_mono_nanos_now();
v___x_2847_ = lean_float_of_nat(v___y_2838_);
v___x_2848_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_2849_ = lean_float_div(v___x_2847_, v___x_2848_);
v___x_2850_ = lean_float_of_nat(v___x_2846_);
v___x_2851_ = lean_float_div(v___x_2850_, v___x_2848_);
v___x_2852_ = lean_box_float(v___x_2849_);
v___x_2853_ = lean_box_float(v___x_2851_);
v___x_2854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2854_, 0, v___x_2852_);
lean_ctor_set(v___x_2854_, 1, v___x_2853_);
v___x_2855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2855_, 0, v_a_2845_);
lean_ctor_set(v___x_2855_, 1, v___x_2854_);
lean_inc_ref(v___y_2837_);
lean_inc(v___y_2824_);
v___x_2856_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2824_, v___y_2829_, v___y_2837_, v___y_2827_, v___y_2841_, v___y_2843_, v___y_2830_, v___x_2855_, v___y_2831_, v___y_2839_, v___y_2836_, v___y_2844_, v___y_2826_, v___y_2832_, v___y_2842_, v___y_2840_, v___y_2828_, v___y_2835_, v___y_2825_);
v___y_2796_ = v___y_2826_;
v___y_2797_ = v___y_2825_;
v___y_2798_ = v___y_2831_;
v___y_2799_ = v___y_2828_;
v___y_2800_ = v___y_2832_;
v___y_2801_ = v___y_2833_;
v___y_2802_ = v___y_2835_;
v___y_2803_ = v___y_2834_;
v___y_2804_ = v___y_2836_;
v___y_2805_ = v___y_2839_;
v___y_2806_ = v___y_2840_;
v___y_2807_ = v___y_2842_;
v___y_2808_ = v___y_2844_;
v___y_2809_ = v___x_2856_;
goto v___jp_2795_;
}
v___jp_2857_:
{
lean_object* v___x_2880_; double v___x_2881_; double v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; 
v___x_2880_ = lean_io_get_num_heartbeats();
v___x_2881_ = lean_float_of_nat(v___y_2877_);
v___x_2882_ = lean_float_of_nat(v___x_2880_);
v___x_2883_ = lean_box_float(v___x_2881_);
v___x_2884_ = lean_box_float(v___x_2882_);
v___x_2885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2885_, 0, v___x_2883_);
lean_ctor_set(v___x_2885_, 1, v___x_2884_);
v___x_2886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2886_, 0, v_a_2879_);
lean_ctor_set(v___x_2886_, 1, v___x_2885_);
lean_inc_ref(v___y_2871_);
lean_inc(v___y_2858_);
v___x_2887_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2858_, v___y_2863_, v___y_2871_, v___y_2861_, v___y_2874_, v___y_2876_, v___y_2864_, v___x_2886_, v___y_2865_, v___y_2872_, v___y_2870_, v___y_2878_, v___y_2860_, v___y_2866_, v___y_2875_, v___y_2873_, v___y_2862_, v___y_2869_, v___y_2859_);
v___y_2796_ = v___y_2860_;
v___y_2797_ = v___y_2859_;
v___y_2798_ = v___y_2865_;
v___y_2799_ = v___y_2862_;
v___y_2800_ = v___y_2866_;
v___y_2801_ = v___y_2867_;
v___y_2802_ = v___y_2869_;
v___y_2803_ = v___y_2868_;
v___y_2804_ = v___y_2870_;
v___y_2805_ = v___y_2872_;
v___y_2806_ = v___y_2873_;
v___y_2807_ = v___y_2875_;
v___y_2808_ = v___y_2878_;
v___y_2809_ = v___x_2887_;
goto v___jp_2795_;
}
v___jp_2888_:
{
lean_object* v___x_2909_; lean_object* v_a_2910_; lean_object* v___x_2911_; uint8_t v___x_2912_; 
v___x_2909_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2891_);
v_a_2910_ = lean_ctor_get(v___x_2909_, 0);
lean_inc(v_a_2910_);
lean_dec_ref(v___x_2909_);
v___x_2911_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2912_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2893_, v___x_2911_);
if (v___x_2912_ == 0)
{
lean_object* v___x_2913_; lean_object* v___x_2914_; 
v___x_2913_ = lean_io_mono_nanos_now();
lean_inc(v___y_2891_);
lean_inc_ref(v___y_2901_);
lean_inc(v___y_2894_);
lean_inc_ref(v___y_2906_);
lean_inc(v___y_2907_);
lean_inc_ref(v___y_2898_);
lean_inc(v___y_2892_);
lean_inc_ref(v___y_2908_);
lean_inc(v___y_2902_);
lean_inc(v___y_2904_);
lean_inc_ref(v___y_2897_);
v___x_2914_ = lean_apply_12(v___y_2889_, v___y_2897_, v___y_2904_, v___y_2902_, v___y_2908_, v___y_2892_, v___y_2898_, v___y_2907_, v___y_2906_, v___y_2894_, v___y_2901_, v___y_2891_, lean_box(0));
if (lean_obj_tag(v___x_2914_) == 0)
{
lean_object* v_a_2915_; lean_object* v___x_2917_; uint8_t v_isShared_2918_; uint8_t v_isSharedCheck_2922_; 
v_a_2915_ = lean_ctor_get(v___x_2914_, 0);
v_isSharedCheck_2922_ = !lean_is_exclusive(v___x_2914_);
if (v_isSharedCheck_2922_ == 0)
{
v___x_2917_ = v___x_2914_;
v_isShared_2918_ = v_isSharedCheck_2922_;
goto v_resetjp_2916_;
}
else
{
lean_inc(v_a_2915_);
lean_dec(v___x_2914_);
v___x_2917_ = lean_box(0);
v_isShared_2918_ = v_isSharedCheck_2922_;
goto v_resetjp_2916_;
}
v_resetjp_2916_:
{
lean_object* v___x_2920_; 
if (v_isShared_2918_ == 0)
{
lean_ctor_set_tag(v___x_2917_, 1);
v___x_2920_ = v___x_2917_;
goto v_reusejp_2919_;
}
else
{
lean_object* v_reuseFailAlloc_2921_; 
v_reuseFailAlloc_2921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2921_, 0, v_a_2915_);
v___x_2920_ = v_reuseFailAlloc_2921_;
goto v_reusejp_2919_;
}
v_reusejp_2919_:
{
v___y_2824_ = v___y_2890_;
v___y_2825_ = v___y_2891_;
v___y_2826_ = v___y_2892_;
v___y_2827_ = v___y_2893_;
v___y_2828_ = v___y_2894_;
v___y_2829_ = v___y_2895_;
v___y_2830_ = v___y_2896_;
v___y_2831_ = v___y_2897_;
v___y_2832_ = v___y_2898_;
v___y_2833_ = v___y_2899_;
v___y_2834_ = v___y_2900_;
v___y_2835_ = v___y_2901_;
v___y_2836_ = v___y_2902_;
v___y_2837_ = v___y_2903_;
v___y_2838_ = v___x_2913_;
v___y_2839_ = v___y_2904_;
v___y_2840_ = v___y_2906_;
v___y_2841_ = v___y_2905_;
v___y_2842_ = v___y_2907_;
v___y_2843_ = v_a_2910_;
v___y_2844_ = v___y_2908_;
v_a_2845_ = v___x_2920_;
goto v___jp_2823_;
}
}
}
else
{
lean_object* v_a_2923_; lean_object* v___x_2925_; uint8_t v_isShared_2926_; uint8_t v_isSharedCheck_2930_; 
v_a_2923_ = lean_ctor_get(v___x_2914_, 0);
v_isSharedCheck_2930_ = !lean_is_exclusive(v___x_2914_);
if (v_isSharedCheck_2930_ == 0)
{
v___x_2925_ = v___x_2914_;
v_isShared_2926_ = v_isSharedCheck_2930_;
goto v_resetjp_2924_;
}
else
{
lean_inc(v_a_2923_);
lean_dec(v___x_2914_);
v___x_2925_ = lean_box(0);
v_isShared_2926_ = v_isSharedCheck_2930_;
goto v_resetjp_2924_;
}
v_resetjp_2924_:
{
lean_object* v___x_2928_; 
if (v_isShared_2926_ == 0)
{
lean_ctor_set_tag(v___x_2925_, 0);
v___x_2928_ = v___x_2925_;
goto v_reusejp_2927_;
}
else
{
lean_object* v_reuseFailAlloc_2929_; 
v_reuseFailAlloc_2929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2929_, 0, v_a_2923_);
v___x_2928_ = v_reuseFailAlloc_2929_;
goto v_reusejp_2927_;
}
v_reusejp_2927_:
{
v___y_2824_ = v___y_2890_;
v___y_2825_ = v___y_2891_;
v___y_2826_ = v___y_2892_;
v___y_2827_ = v___y_2893_;
v___y_2828_ = v___y_2894_;
v___y_2829_ = v___y_2895_;
v___y_2830_ = v___y_2896_;
v___y_2831_ = v___y_2897_;
v___y_2832_ = v___y_2898_;
v___y_2833_ = v___y_2899_;
v___y_2834_ = v___y_2900_;
v___y_2835_ = v___y_2901_;
v___y_2836_ = v___y_2902_;
v___y_2837_ = v___y_2903_;
v___y_2838_ = v___x_2913_;
v___y_2839_ = v___y_2904_;
v___y_2840_ = v___y_2906_;
v___y_2841_ = v___y_2905_;
v___y_2842_ = v___y_2907_;
v___y_2843_ = v_a_2910_;
v___y_2844_ = v___y_2908_;
v_a_2845_ = v___x_2928_;
goto v___jp_2823_;
}
}
}
}
else
{
lean_object* v___x_2931_; lean_object* v___x_2932_; 
v___x_2931_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2891_);
lean_inc_ref(v___y_2901_);
lean_inc(v___y_2894_);
lean_inc_ref(v___y_2906_);
lean_inc(v___y_2907_);
lean_inc_ref(v___y_2898_);
lean_inc(v___y_2892_);
lean_inc_ref(v___y_2908_);
lean_inc(v___y_2902_);
lean_inc(v___y_2904_);
lean_inc_ref(v___y_2897_);
v___x_2932_ = lean_apply_12(v___y_2889_, v___y_2897_, v___y_2904_, v___y_2902_, v___y_2908_, v___y_2892_, v___y_2898_, v___y_2907_, v___y_2906_, v___y_2894_, v___y_2901_, v___y_2891_, lean_box(0));
if (lean_obj_tag(v___x_2932_) == 0)
{
lean_object* v_a_2933_; lean_object* v___x_2935_; uint8_t v_isShared_2936_; uint8_t v_isSharedCheck_2940_; 
v_a_2933_ = lean_ctor_get(v___x_2932_, 0);
v_isSharedCheck_2940_ = !lean_is_exclusive(v___x_2932_);
if (v_isSharedCheck_2940_ == 0)
{
v___x_2935_ = v___x_2932_;
v_isShared_2936_ = v_isSharedCheck_2940_;
goto v_resetjp_2934_;
}
else
{
lean_inc(v_a_2933_);
lean_dec(v___x_2932_);
v___x_2935_ = lean_box(0);
v_isShared_2936_ = v_isSharedCheck_2940_;
goto v_resetjp_2934_;
}
v_resetjp_2934_:
{
lean_object* v___x_2938_; 
if (v_isShared_2936_ == 0)
{
lean_ctor_set_tag(v___x_2935_, 1);
v___x_2938_ = v___x_2935_;
goto v_reusejp_2937_;
}
else
{
lean_object* v_reuseFailAlloc_2939_; 
v_reuseFailAlloc_2939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2939_, 0, v_a_2933_);
v___x_2938_ = v_reuseFailAlloc_2939_;
goto v_reusejp_2937_;
}
v_reusejp_2937_:
{
v___y_2858_ = v___y_2890_;
v___y_2859_ = v___y_2891_;
v___y_2860_ = v___y_2892_;
v___y_2861_ = v___y_2893_;
v___y_2862_ = v___y_2894_;
v___y_2863_ = v___y_2895_;
v___y_2864_ = v___y_2896_;
v___y_2865_ = v___y_2897_;
v___y_2866_ = v___y_2898_;
v___y_2867_ = v___y_2899_;
v___y_2868_ = v___y_2900_;
v___y_2869_ = v___y_2901_;
v___y_2870_ = v___y_2902_;
v___y_2871_ = v___y_2903_;
v___y_2872_ = v___y_2904_;
v___y_2873_ = v___y_2906_;
v___y_2874_ = v___y_2905_;
v___y_2875_ = v___y_2907_;
v___y_2876_ = v_a_2910_;
v___y_2877_ = v___x_2931_;
v___y_2878_ = v___y_2908_;
v_a_2879_ = v___x_2938_;
goto v___jp_2857_;
}
}
}
else
{
lean_object* v_a_2941_; lean_object* v___x_2943_; uint8_t v_isShared_2944_; uint8_t v_isSharedCheck_2948_; 
v_a_2941_ = lean_ctor_get(v___x_2932_, 0);
v_isSharedCheck_2948_ = !lean_is_exclusive(v___x_2932_);
if (v_isSharedCheck_2948_ == 0)
{
v___x_2943_ = v___x_2932_;
v_isShared_2944_ = v_isSharedCheck_2948_;
goto v_resetjp_2942_;
}
else
{
lean_inc(v_a_2941_);
lean_dec(v___x_2932_);
v___x_2943_ = lean_box(0);
v_isShared_2944_ = v_isSharedCheck_2948_;
goto v_resetjp_2942_;
}
v_resetjp_2942_:
{
lean_object* v___x_2946_; 
if (v_isShared_2944_ == 0)
{
lean_ctor_set_tag(v___x_2943_, 0);
v___x_2946_ = v___x_2943_;
goto v_reusejp_2945_;
}
else
{
lean_object* v_reuseFailAlloc_2947_; 
v_reuseFailAlloc_2947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2947_, 0, v_a_2941_);
v___x_2946_ = v_reuseFailAlloc_2947_;
goto v_reusejp_2945_;
}
v_reusejp_2945_:
{
v___y_2858_ = v___y_2890_;
v___y_2859_ = v___y_2891_;
v___y_2860_ = v___y_2892_;
v___y_2861_ = v___y_2893_;
v___y_2862_ = v___y_2894_;
v___y_2863_ = v___y_2895_;
v___y_2864_ = v___y_2896_;
v___y_2865_ = v___y_2897_;
v___y_2866_ = v___y_2898_;
v___y_2867_ = v___y_2899_;
v___y_2868_ = v___y_2900_;
v___y_2869_ = v___y_2901_;
v___y_2870_ = v___y_2902_;
v___y_2871_ = v___y_2903_;
v___y_2872_ = v___y_2904_;
v___y_2873_ = v___y_2906_;
v___y_2874_ = v___y_2905_;
v___y_2875_ = v___y_2907_;
v___y_2876_ = v_a_2910_;
v___y_2877_ = v___x_2931_;
v___y_2878_ = v___y_2908_;
v_a_2879_ = v___x_2946_;
goto v___jp_2857_;
}
}
}
}
}
v___jp_2949_:
{
if (lean_obj_tag(v___y_2962_) == 0)
{
lean_object* v_a_2963_; lean_object* v___x_2965_; uint8_t v_isShared_2966_; uint8_t v_isSharedCheck_2994_; 
v_a_2963_ = lean_ctor_get(v___y_2962_, 0);
v_isSharedCheck_2994_ = !lean_is_exclusive(v___y_2962_);
if (v_isSharedCheck_2994_ == 0)
{
v___x_2965_ = v___y_2962_;
v_isShared_2966_ = v_isSharedCheck_2994_;
goto v_resetjp_2964_;
}
else
{
lean_inc(v_a_2963_);
lean_dec(v___y_2962_);
v___x_2965_ = lean_box(0);
v_isShared_2966_ = v_isSharedCheck_2994_;
goto v_resetjp_2964_;
}
v_resetjp_2964_:
{
uint8_t v___x_2967_; uint8_t v___x_2968_; 
v___x_2967_ = 1;
v___x_2968_ = lean_unbox(v_a_2963_);
lean_dec(v_a_2963_);
if (v___x_2968_ == 0)
{
uint8_t v_epr_2969_; 
lean_del_object(v___x_2965_);
v_epr_2969_ = lean_ctor_get_uint8(v___y_2951_, sizeof(void*)*3 + 12);
if (v_epr_2969_ == 0)
{
uint8_t v_structures_2970_; uint8_t v_fixedInt_2971_; uint8_t v_enums_2972_; 
v_structures_2970_ = lean_ctor_get_uint8(v___y_2951_, sizeof(void*)*3 + 5);
v_fixedInt_2971_ = lean_ctor_get_uint8(v___y_2951_, sizeof(void*)*3 + 6);
v_enums_2972_ = lean_ctor_get_uint8(v___y_2951_, sizeof(void*)*3 + 7);
v___y_2762_ = v___y_2951_;
v_structures_2763_ = v_structures_2970_;
v_fixedInt_2764_ = v_fixedInt_2971_;
v_enums_2765_ = v_enums_2972_;
v___y_2766_ = v___x_2967_;
v___y_2767_ = v___y_2959_;
v___y_2768_ = v___y_2953_;
v___y_2769_ = v___y_2952_;
v___y_2770_ = v___y_2961_;
v___y_2771_ = v___y_2956_;
v___y_2772_ = v___y_2960_;
v___y_2773_ = v___y_2957_;
v___y_2774_ = v___y_2954_;
v___y_2775_ = v___y_2958_;
v___y_2776_ = v___y_2950_;
v___y_2777_ = v___y_2955_;
goto v___jp_2761_;
}
else
{
lean_object* v___x_2973_; lean_object* v_toCold_2974_; lean_object* v_options_2975_; uint8_t v_hasTrace_2976_; 
v___x_2973_ = l_Lean_Meta_Tactic_BVDecide_EPR_eprDetectPass;
v_toCold_2974_ = lean_ctor_get(v___y_2950_, 0);
v_options_2975_ = lean_ctor_get(v_toCold_2974_, 2);
v_hasTrace_2976_ = lean_ctor_get_uint8(v_options_2975_, sizeof(void*)*1);
if (v_hasTrace_2976_ == 0)
{
lean_object* v_run_x27_2977_; lean_object* v___x_2978_; 
v_run_x27_2977_ = lean_ctor_get(v___x_2973_, 1);
lean_inc_ref(v_run_x27_2977_);
lean_inc(v___y_2955_);
lean_inc_ref(v___y_2950_);
lean_inc(v___y_2958_);
lean_inc_ref(v___y_2954_);
lean_inc(v___y_2957_);
lean_inc_ref(v___y_2960_);
lean_inc(v___y_2956_);
lean_inc_ref(v___y_2961_);
lean_inc(v___y_2952_);
lean_inc(v___y_2953_);
lean_inc_ref(v___y_2959_);
v___x_2978_ = lean_apply_12(v_run_x27_2977_, v___y_2959_, v___y_2953_, v___y_2952_, v___y_2961_, v___y_2956_, v___y_2960_, v___y_2957_, v___y_2954_, v___y_2958_, v___y_2950_, v___y_2955_, lean_box(0));
v___y_2796_ = v___y_2956_;
v___y_2797_ = v___y_2955_;
v___y_2798_ = v___y_2959_;
v___y_2799_ = v___y_2958_;
v___y_2800_ = v___y_2960_;
v___y_2801_ = v___x_2967_;
v___y_2802_ = v___y_2950_;
v___y_2803_ = v___y_2951_;
v___y_2804_ = v___y_2952_;
v___y_2805_ = v___y_2953_;
v___y_2806_ = v___y_2954_;
v___y_2807_ = v___y_2957_;
v___y_2808_ = v___y_2961_;
v___y_2809_ = v___x_2978_;
goto v___jp_2795_;
}
else
{
lean_object* v_name_2979_; lean_object* v_run_x27_2980_; lean_object* v_inheritedTraceOptions_2981_; lean_object* v___f_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; uint8_t v___x_2986_; 
v_name_2979_ = lean_ctor_get(v___x_2973_, 0);
v_run_x27_2980_ = lean_ctor_get(v___x_2973_, 1);
v_inheritedTraceOptions_2981_ = lean_ctor_get(v_toCold_2974_, 11);
lean_inc(v_name_2979_);
v___f_2982_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2982_, 0, v_name_2979_);
v___x_2983_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2984_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_2985_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2986_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2981_, v_options_2975_, v___x_2985_);
if (v___x_2986_ == 0)
{
lean_object* v___x_2987_; uint8_t v___x_2988_; 
v___x_2987_ = l_Lean_trace_profiler;
v___x_2988_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2975_, v___x_2987_);
if (v___x_2988_ == 0)
{
lean_object* v___x_2989_; 
lean_dec_ref(v___f_2982_);
lean_inc_ref(v_run_x27_2980_);
lean_inc(v___y_2955_);
lean_inc_ref(v___y_2950_);
lean_inc(v___y_2958_);
lean_inc_ref(v___y_2954_);
lean_inc(v___y_2957_);
lean_inc_ref(v___y_2960_);
lean_inc(v___y_2956_);
lean_inc_ref(v___y_2961_);
lean_inc(v___y_2952_);
lean_inc(v___y_2953_);
lean_inc_ref(v___y_2959_);
v___x_2989_ = lean_apply_12(v_run_x27_2980_, v___y_2959_, v___y_2953_, v___y_2952_, v___y_2961_, v___y_2956_, v___y_2960_, v___y_2957_, v___y_2954_, v___y_2958_, v___y_2950_, v___y_2955_, lean_box(0));
v___y_2796_ = v___y_2956_;
v___y_2797_ = v___y_2955_;
v___y_2798_ = v___y_2959_;
v___y_2799_ = v___y_2958_;
v___y_2800_ = v___y_2960_;
v___y_2801_ = v___x_2967_;
v___y_2802_ = v___y_2950_;
v___y_2803_ = v___y_2951_;
v___y_2804_ = v___y_2952_;
v___y_2805_ = v___y_2953_;
v___y_2806_ = v___y_2954_;
v___y_2807_ = v___y_2957_;
v___y_2808_ = v___y_2961_;
v___y_2809_ = v___x_2989_;
goto v___jp_2795_;
}
else
{
lean_inc_ref(v_run_x27_2980_);
v___y_2889_ = v_run_x27_2980_;
v___y_2890_ = v___x_2983_;
v___y_2891_ = v___y_2955_;
v___y_2892_ = v___y_2956_;
v___y_2893_ = v_options_2975_;
v___y_2894_ = v___y_2958_;
v___y_2895_ = v_hasTrace_2976_;
v___y_2896_ = v___f_2982_;
v___y_2897_ = v___y_2959_;
v___y_2898_ = v___y_2960_;
v___y_2899_ = v___x_2967_;
v___y_2900_ = v___y_2951_;
v___y_2901_ = v___y_2950_;
v___y_2902_ = v___y_2952_;
v___y_2903_ = v___x_2984_;
v___y_2904_ = v___y_2953_;
v___y_2905_ = v___x_2986_;
v___y_2906_ = v___y_2954_;
v___y_2907_ = v___y_2957_;
v___y_2908_ = v___y_2961_;
goto v___jp_2888_;
}
}
else
{
lean_inc_ref(v_run_x27_2980_);
v___y_2889_ = v_run_x27_2980_;
v___y_2890_ = v___x_2983_;
v___y_2891_ = v___y_2955_;
v___y_2892_ = v___y_2956_;
v___y_2893_ = v_options_2975_;
v___y_2894_ = v___y_2958_;
v___y_2895_ = v_hasTrace_2976_;
v___y_2896_ = v___f_2982_;
v___y_2897_ = v___y_2959_;
v___y_2898_ = v___y_2960_;
v___y_2899_ = v___x_2967_;
v___y_2900_ = v___y_2951_;
v___y_2901_ = v___y_2950_;
v___y_2902_ = v___y_2952_;
v___y_2903_ = v___x_2984_;
v___y_2904_ = v___y_2953_;
v___y_2905_ = v___x_2986_;
v___y_2906_ = v___y_2954_;
v___y_2907_ = v___y_2957_;
v___y_2908_ = v___y_2961_;
goto v___jp_2888_;
}
}
}
}
else
{
lean_object* v___x_2990_; lean_object* v___x_2992_; 
v___x_2990_ = lean_box(v___x_2967_);
if (v_isShared_2966_ == 0)
{
lean_ctor_set(v___x_2965_, 0, v___x_2990_);
v___x_2992_ = v___x_2965_;
goto v_reusejp_2991_;
}
else
{
lean_object* v_reuseFailAlloc_2993_; 
v_reuseFailAlloc_2993_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2993_, 0, v___x_2990_);
v___x_2992_ = v_reuseFailAlloc_2993_;
goto v_reusejp_2991_;
}
v_reusejp_2991_:
{
return v___x_2992_;
}
}
}
}
else
{
return v___y_2962_;
}
}
v___jp_2995_:
{
lean_object* v___x_3017_; double v___x_3018_; double v___x_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; 
v___x_3017_ = lean_io_get_num_heartbeats();
v___x_3018_ = lean_float_of_nat(v___y_3007_);
v___x_3019_ = lean_float_of_nat(v___x_3017_);
v___x_3020_ = lean_box_float(v___x_3018_);
v___x_3021_ = lean_box_float(v___x_3019_);
v___x_3022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3022_, 0, v___x_3020_);
lean_ctor_set(v___x_3022_, 1, v___x_3021_);
v___x_3023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3023_, 0, v_a_3016_);
lean_ctor_set(v___x_3023_, 1, v___x_3022_);
lean_inc_ref(v___y_3012_);
lean_inc(v___y_2998_);
v___x_3024_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2998_, v___y_3014_, v___y_3012_, v___y_2997_, v___y_2996_, v___y_3008_, v___y_3002_, v___x_3023_, v___y_3003_, v___y_3010_, v___y_3009_, v___y_3015_, v___y_3000_, v___y_3004_, v___y_3013_, v___y_3011_, v___y_3001_, v___y_3006_, v___y_2999_);
v___y_2950_ = v___y_3006_;
v___y_2951_ = v___y_3005_;
v___y_2952_ = v___y_3009_;
v___y_2953_ = v___y_3010_;
v___y_2954_ = v___y_3011_;
v___y_2955_ = v___y_2999_;
v___y_2956_ = v___y_3000_;
v___y_2957_ = v___y_3013_;
v___y_2958_ = v___y_3001_;
v___y_2959_ = v___y_3003_;
v___y_2960_ = v___y_3004_;
v___y_2961_ = v___y_3015_;
v___y_2962_ = v___x_3024_;
goto v___jp_2949_;
}
v___jp_3025_:
{
lean_object* v___x_3047_; double v___x_3048_; double v___x_3049_; double v___x_3050_; double v___x_3051_; double v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; 
v___x_3047_ = lean_io_mono_nanos_now();
v___x_3048_ = lean_float_of_nat(v___y_3026_);
v___x_3049_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_3050_ = lean_float_div(v___x_3048_, v___x_3049_);
v___x_3051_ = lean_float_of_nat(v___x_3047_);
v___x_3052_ = lean_float_div(v___x_3051_, v___x_3049_);
v___x_3053_ = lean_box_float(v___x_3050_);
v___x_3054_ = lean_box_float(v___x_3052_);
v___x_3055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3055_, 0, v___x_3053_);
lean_ctor_set(v___x_3055_, 1, v___x_3054_);
v___x_3056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3056_, 0, v_a_3046_);
lean_ctor_set(v___x_3056_, 1, v___x_3055_);
lean_inc_ref(v___y_3042_);
lean_inc(v___y_3029_);
v___x_3057_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_3029_, v___y_3044_, v___y_3042_, v___y_3028_, v___y_3027_, v___y_3038_, v___y_3033_, v___x_3056_, v___y_3034_, v___y_3040_, v___y_3039_, v___y_3045_, v___y_3031_, v___y_3035_, v___y_3043_, v___y_3041_, v___y_3032_, v___y_3037_, v___y_3030_);
v___y_2950_ = v___y_3037_;
v___y_2951_ = v___y_3036_;
v___y_2952_ = v___y_3039_;
v___y_2953_ = v___y_3040_;
v___y_2954_ = v___y_3041_;
v___y_2955_ = v___y_3030_;
v___y_2956_ = v___y_3031_;
v___y_2957_ = v___y_3043_;
v___y_2958_ = v___y_3032_;
v___y_2959_ = v___y_3034_;
v___y_2960_ = v___y_3035_;
v___y_2961_ = v___y_3045_;
v___y_2962_ = v___x_3057_;
goto v___jp_2949_;
}
v___jp_3058_:
{
lean_object* v___x_3078_; lean_object* v_a_3079_; lean_object* v___x_3080_; uint8_t v___x_3081_; 
v___x_3078_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_3062_);
v_a_3079_ = lean_ctor_get(v___x_3078_, 0);
lean_inc(v_a_3079_);
lean_dec_ref(v___x_3078_);
v___x_3080_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3081_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_3060_, v___x_3080_);
if (v___x_3081_ == 0)
{
lean_object* v___x_3082_; lean_object* v___x_3083_; 
v___x_3082_ = lean_io_mono_nanos_now();
lean_inc(v___y_3062_);
lean_inc_ref(v___y_3069_);
lean_inc(v___y_3064_);
lean_inc_ref(v___y_3073_);
lean_inc(v___y_3074_);
lean_inc_ref(v___y_3067_);
lean_inc(v___y_3063_);
lean_inc_ref(v___y_3077_);
lean_inc(v___y_3070_);
lean_inc(v___y_3071_);
lean_inc_ref(v___y_3066_);
v___x_3083_ = lean_apply_12(v___y_3076_, v___y_3066_, v___y_3071_, v___y_3070_, v___y_3077_, v___y_3063_, v___y_3067_, v___y_3074_, v___y_3073_, v___y_3064_, v___y_3069_, v___y_3062_, lean_box(0));
if (lean_obj_tag(v___x_3083_) == 0)
{
lean_object* v_a_3084_; lean_object* v___x_3086_; uint8_t v_isShared_3087_; uint8_t v_isSharedCheck_3091_; 
v_a_3084_ = lean_ctor_get(v___x_3083_, 0);
v_isSharedCheck_3091_ = !lean_is_exclusive(v___x_3083_);
if (v_isSharedCheck_3091_ == 0)
{
v___x_3086_ = v___x_3083_;
v_isShared_3087_ = v_isSharedCheck_3091_;
goto v_resetjp_3085_;
}
else
{
lean_inc(v_a_3084_);
lean_dec(v___x_3083_);
v___x_3086_ = lean_box(0);
v_isShared_3087_ = v_isSharedCheck_3091_;
goto v_resetjp_3085_;
}
v_resetjp_3085_:
{
lean_object* v___x_3089_; 
if (v_isShared_3087_ == 0)
{
lean_ctor_set_tag(v___x_3086_, 1);
v___x_3089_ = v___x_3086_;
goto v_reusejp_3088_;
}
else
{
lean_object* v_reuseFailAlloc_3090_; 
v_reuseFailAlloc_3090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3090_, 0, v_a_3084_);
v___x_3089_ = v_reuseFailAlloc_3090_;
goto v_reusejp_3088_;
}
v_reusejp_3088_:
{
v___y_3026_ = v___x_3082_;
v___y_3027_ = v___y_3059_;
v___y_3028_ = v___y_3060_;
v___y_3029_ = v___y_3061_;
v___y_3030_ = v___y_3062_;
v___y_3031_ = v___y_3063_;
v___y_3032_ = v___y_3064_;
v___y_3033_ = v___y_3065_;
v___y_3034_ = v___y_3066_;
v___y_3035_ = v___y_3067_;
v___y_3036_ = v___y_3068_;
v___y_3037_ = v___y_3069_;
v___y_3038_ = v_a_3079_;
v___y_3039_ = v___y_3070_;
v___y_3040_ = v___y_3071_;
v___y_3041_ = v___y_3073_;
v___y_3042_ = v___y_3072_;
v___y_3043_ = v___y_3074_;
v___y_3044_ = v___y_3075_;
v___y_3045_ = v___y_3077_;
v_a_3046_ = v___x_3089_;
goto v___jp_3025_;
}
}
}
else
{
lean_object* v_a_3092_; lean_object* v___x_3094_; uint8_t v_isShared_3095_; uint8_t v_isSharedCheck_3099_; 
v_a_3092_ = lean_ctor_get(v___x_3083_, 0);
v_isSharedCheck_3099_ = !lean_is_exclusive(v___x_3083_);
if (v_isSharedCheck_3099_ == 0)
{
v___x_3094_ = v___x_3083_;
v_isShared_3095_ = v_isSharedCheck_3099_;
goto v_resetjp_3093_;
}
else
{
lean_inc(v_a_3092_);
lean_dec(v___x_3083_);
v___x_3094_ = lean_box(0);
v_isShared_3095_ = v_isSharedCheck_3099_;
goto v_resetjp_3093_;
}
v_resetjp_3093_:
{
lean_object* v___x_3097_; 
if (v_isShared_3095_ == 0)
{
lean_ctor_set_tag(v___x_3094_, 0);
v___x_3097_ = v___x_3094_;
goto v_reusejp_3096_;
}
else
{
lean_object* v_reuseFailAlloc_3098_; 
v_reuseFailAlloc_3098_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3098_, 0, v_a_3092_);
v___x_3097_ = v_reuseFailAlloc_3098_;
goto v_reusejp_3096_;
}
v_reusejp_3096_:
{
v___y_3026_ = v___x_3082_;
v___y_3027_ = v___y_3059_;
v___y_3028_ = v___y_3060_;
v___y_3029_ = v___y_3061_;
v___y_3030_ = v___y_3062_;
v___y_3031_ = v___y_3063_;
v___y_3032_ = v___y_3064_;
v___y_3033_ = v___y_3065_;
v___y_3034_ = v___y_3066_;
v___y_3035_ = v___y_3067_;
v___y_3036_ = v___y_3068_;
v___y_3037_ = v___y_3069_;
v___y_3038_ = v_a_3079_;
v___y_3039_ = v___y_3070_;
v___y_3040_ = v___y_3071_;
v___y_3041_ = v___y_3073_;
v___y_3042_ = v___y_3072_;
v___y_3043_ = v___y_3074_;
v___y_3044_ = v___y_3075_;
v___y_3045_ = v___y_3077_;
v_a_3046_ = v___x_3097_;
goto v___jp_3025_;
}
}
}
}
else
{
lean_object* v___x_3100_; lean_object* v___x_3101_; 
v___x_3100_ = lean_io_get_num_heartbeats();
lean_inc(v___y_3062_);
lean_inc_ref(v___y_3069_);
lean_inc(v___y_3064_);
lean_inc_ref(v___y_3073_);
lean_inc(v___y_3074_);
lean_inc_ref(v___y_3067_);
lean_inc(v___y_3063_);
lean_inc_ref(v___y_3077_);
lean_inc(v___y_3070_);
lean_inc(v___y_3071_);
lean_inc_ref(v___y_3066_);
v___x_3101_ = lean_apply_12(v___y_3076_, v___y_3066_, v___y_3071_, v___y_3070_, v___y_3077_, v___y_3063_, v___y_3067_, v___y_3074_, v___y_3073_, v___y_3064_, v___y_3069_, v___y_3062_, lean_box(0));
if (lean_obj_tag(v___x_3101_) == 0)
{
lean_object* v_a_3102_; lean_object* v___x_3104_; uint8_t v_isShared_3105_; uint8_t v_isSharedCheck_3109_; 
v_a_3102_ = lean_ctor_get(v___x_3101_, 0);
v_isSharedCheck_3109_ = !lean_is_exclusive(v___x_3101_);
if (v_isSharedCheck_3109_ == 0)
{
v___x_3104_ = v___x_3101_;
v_isShared_3105_ = v_isSharedCheck_3109_;
goto v_resetjp_3103_;
}
else
{
lean_inc(v_a_3102_);
lean_dec(v___x_3101_);
v___x_3104_ = lean_box(0);
v_isShared_3105_ = v_isSharedCheck_3109_;
goto v_resetjp_3103_;
}
v_resetjp_3103_:
{
lean_object* v___x_3107_; 
if (v_isShared_3105_ == 0)
{
lean_ctor_set_tag(v___x_3104_, 1);
v___x_3107_ = v___x_3104_;
goto v_reusejp_3106_;
}
else
{
lean_object* v_reuseFailAlloc_3108_; 
v_reuseFailAlloc_3108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3108_, 0, v_a_3102_);
v___x_3107_ = v_reuseFailAlloc_3108_;
goto v_reusejp_3106_;
}
v_reusejp_3106_:
{
v___y_2996_ = v___y_3059_;
v___y_2997_ = v___y_3060_;
v___y_2998_ = v___y_3061_;
v___y_2999_ = v___y_3062_;
v___y_3000_ = v___y_3063_;
v___y_3001_ = v___y_3064_;
v___y_3002_ = v___y_3065_;
v___y_3003_ = v___y_3066_;
v___y_3004_ = v___y_3067_;
v___y_3005_ = v___y_3068_;
v___y_3006_ = v___y_3069_;
v___y_3007_ = v___x_3100_;
v___y_3008_ = v_a_3079_;
v___y_3009_ = v___y_3070_;
v___y_3010_ = v___y_3071_;
v___y_3011_ = v___y_3073_;
v___y_3012_ = v___y_3072_;
v___y_3013_ = v___y_3074_;
v___y_3014_ = v___y_3075_;
v___y_3015_ = v___y_3077_;
v_a_3016_ = v___x_3107_;
goto v___jp_2995_;
}
}
}
else
{
lean_object* v_a_3110_; lean_object* v___x_3112_; uint8_t v_isShared_3113_; uint8_t v_isSharedCheck_3117_; 
v_a_3110_ = lean_ctor_get(v___x_3101_, 0);
v_isSharedCheck_3117_ = !lean_is_exclusive(v___x_3101_);
if (v_isSharedCheck_3117_ == 0)
{
v___x_3112_ = v___x_3101_;
v_isShared_3113_ = v_isSharedCheck_3117_;
goto v_resetjp_3111_;
}
else
{
lean_inc(v_a_3110_);
lean_dec(v___x_3101_);
v___x_3112_ = lean_box(0);
v_isShared_3113_ = v_isSharedCheck_3117_;
goto v_resetjp_3111_;
}
v_resetjp_3111_:
{
lean_object* v___x_3115_; 
if (v_isShared_3113_ == 0)
{
lean_ctor_set_tag(v___x_3112_, 0);
v___x_3115_ = v___x_3112_;
goto v_reusejp_3114_;
}
else
{
lean_object* v_reuseFailAlloc_3116_; 
v_reuseFailAlloc_3116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3116_, 0, v_a_3110_);
v___x_3115_ = v_reuseFailAlloc_3116_;
goto v_reusejp_3114_;
}
v_reusejp_3114_:
{
v___y_2996_ = v___y_3059_;
v___y_2997_ = v___y_3060_;
v___y_2998_ = v___y_3061_;
v___y_2999_ = v___y_3062_;
v___y_3000_ = v___y_3063_;
v___y_3001_ = v___y_3064_;
v___y_3002_ = v___y_3065_;
v___y_3003_ = v___y_3066_;
v___y_3004_ = v___y_3067_;
v___y_3005_ = v___y_3068_;
v___y_3006_ = v___y_3069_;
v___y_3007_ = v___x_3100_;
v___y_3008_ = v_a_3079_;
v___y_3009_ = v___y_3070_;
v___y_3010_ = v___y_3071_;
v___y_3011_ = v___y_3073_;
v___y_3012_ = v___y_3072_;
v___y_3013_ = v___y_3074_;
v___y_3014_ = v___y_3075_;
v___y_3015_ = v___y_3077_;
v_a_3016_ = v___x_3115_;
goto v___jp_2995_;
}
}
}
}
}
v___jp_3118_:
{
lean_object* v___x_3131_; lean_object* v_toCold_3132_; lean_object* v_options_3133_; uint8_t v_hasTrace_3134_; 
v___x_3131_ = l_Lean_Meta_Tactic_BVDecide_Normalize_reductionPass;
v_toCold_3132_ = lean_ctor_get(v___y_3129_, 0);
v_options_3133_ = lean_ctor_get(v_toCold_3132_, 2);
v_hasTrace_3134_ = lean_ctor_get_uint8(v_options_3133_, sizeof(void*)*1);
if (v_hasTrace_3134_ == 0)
{
lean_object* v_run_x27_3135_; lean_object* v___x_3136_; 
v_run_x27_3135_ = lean_ctor_get(v___x_3131_, 1);
lean_inc_ref(v_run_x27_3135_);
lean_inc(v___y_3130_);
lean_inc_ref(v___y_3129_);
lean_inc(v___y_3128_);
lean_inc_ref(v___y_3127_);
lean_inc(v___y_3126_);
lean_inc_ref(v___y_3125_);
lean_inc(v___y_3124_);
lean_inc_ref(v___y_3123_);
lean_inc(v___y_3122_);
lean_inc(v___y_3121_);
lean_inc_ref(v___y_3120_);
v___x_3136_ = lean_apply_12(v_run_x27_3135_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_, v___y_3125_, v___y_3126_, v___y_3127_, v___y_3128_, v___y_3129_, v___y_3130_, lean_box(0));
v___y_2950_ = v___y_3129_;
v___y_2951_ = v___y_3119_;
v___y_2952_ = v___y_3122_;
v___y_2953_ = v___y_3121_;
v___y_2954_ = v___y_3127_;
v___y_2955_ = v___y_3130_;
v___y_2956_ = v___y_3124_;
v___y_2957_ = v___y_3126_;
v___y_2958_ = v___y_3128_;
v___y_2959_ = v___y_3120_;
v___y_2960_ = v___y_3125_;
v___y_2961_ = v___y_3123_;
v___y_2962_ = v___x_3136_;
goto v___jp_2949_;
}
else
{
lean_object* v_name_3137_; lean_object* v_run_x27_3138_; lean_object* v_inheritedTraceOptions_3139_; lean_object* v___f_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; uint8_t v___x_3144_; 
v_name_3137_ = lean_ctor_get(v___x_3131_, 0);
v_run_x27_3138_ = lean_ctor_get(v___x_3131_, 1);
v_inheritedTraceOptions_3139_ = lean_ctor_get(v_toCold_3132_, 11);
lean_inc(v_name_3137_);
v___f_3140_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_3140_, 0, v_name_3137_);
v___x_3141_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_3142_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_3143_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_3144_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3139_, v_options_3133_, v___x_3143_);
if (v___x_3144_ == 0)
{
lean_object* v___x_3145_; uint8_t v___x_3146_; 
v___x_3145_ = l_Lean_trace_profiler;
v___x_3146_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_3133_, v___x_3145_);
if (v___x_3146_ == 0)
{
lean_object* v___x_3147_; 
lean_dec_ref(v___f_3140_);
lean_inc_ref(v_run_x27_3138_);
lean_inc(v___y_3130_);
lean_inc_ref(v___y_3129_);
lean_inc(v___y_3128_);
lean_inc_ref(v___y_3127_);
lean_inc(v___y_3126_);
lean_inc_ref(v___y_3125_);
lean_inc(v___y_3124_);
lean_inc_ref(v___y_3123_);
lean_inc(v___y_3122_);
lean_inc(v___y_3121_);
lean_inc_ref(v___y_3120_);
v___x_3147_ = lean_apply_12(v_run_x27_3138_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_, v___y_3125_, v___y_3126_, v___y_3127_, v___y_3128_, v___y_3129_, v___y_3130_, lean_box(0));
v___y_2950_ = v___y_3129_;
v___y_2951_ = v___y_3119_;
v___y_2952_ = v___y_3122_;
v___y_2953_ = v___y_3121_;
v___y_2954_ = v___y_3127_;
v___y_2955_ = v___y_3130_;
v___y_2956_ = v___y_3124_;
v___y_2957_ = v___y_3126_;
v___y_2958_ = v___y_3128_;
v___y_2959_ = v___y_3120_;
v___y_2960_ = v___y_3125_;
v___y_2961_ = v___y_3123_;
v___y_2962_ = v___x_3147_;
goto v___jp_2949_;
}
else
{
lean_inc_ref(v_run_x27_3138_);
v___y_3059_ = v___x_3144_;
v___y_3060_ = v_options_3133_;
v___y_3061_ = v___x_3141_;
v___y_3062_ = v___y_3130_;
v___y_3063_ = v___y_3124_;
v___y_3064_ = v___y_3128_;
v___y_3065_ = v___f_3140_;
v___y_3066_ = v___y_3120_;
v___y_3067_ = v___y_3125_;
v___y_3068_ = v___y_3119_;
v___y_3069_ = v___y_3129_;
v___y_3070_ = v___y_3122_;
v___y_3071_ = v___y_3121_;
v___y_3072_ = v___x_3142_;
v___y_3073_ = v___y_3127_;
v___y_3074_ = v___y_3126_;
v___y_3075_ = v_hasTrace_3134_;
v___y_3076_ = v_run_x27_3138_;
v___y_3077_ = v___y_3123_;
goto v___jp_3058_;
}
}
else
{
lean_inc_ref(v_run_x27_3138_);
v___y_3059_ = v___x_3144_;
v___y_3060_ = v_options_3133_;
v___y_3061_ = v___x_3141_;
v___y_3062_ = v___y_3130_;
v___y_3063_ = v___y_3124_;
v___y_3064_ = v___y_3128_;
v___y_3065_ = v___f_3140_;
v___y_3066_ = v___y_3120_;
v___y_3067_ = v___y_3125_;
v___y_3068_ = v___y_3119_;
v___y_3069_ = v___y_3129_;
v___y_3070_ = v___y_3122_;
v___y_3071_ = v___y_3121_;
v___y_3072_ = v___x_3142_;
v___y_3073_ = v___y_3127_;
v___y_3074_ = v___y_3126_;
v___y_3075_ = v_hasTrace_3134_;
v___y_3076_ = v_run_x27_3138_;
v___y_3077_ = v___y_3123_;
goto v___jp_3058_;
}
}
}
v___jp_3148_:
{
if (lean_obj_tag(v___y_3162_) == 0)
{
lean_object* v_a_3163_; lean_object* v___x_3165_; uint8_t v_isShared_3166_; uint8_t v_isSharedCheck_3172_; 
v_a_3163_ = lean_ctor_get(v___y_3162_, 0);
v_isSharedCheck_3172_ = !lean_is_exclusive(v___y_3162_);
if (v_isSharedCheck_3172_ == 0)
{
v___x_3165_ = v___y_3162_;
v_isShared_3166_ = v_isSharedCheck_3172_;
goto v_resetjp_3164_;
}
else
{
lean_inc(v_a_3163_);
lean_dec(v___y_3162_);
v___x_3165_ = lean_box(0);
v_isShared_3166_ = v_isSharedCheck_3172_;
goto v_resetjp_3164_;
}
v_resetjp_3164_:
{
uint8_t v___x_3167_; 
v___x_3167_ = lean_unbox(v_a_3163_);
lean_dec(v_a_3163_);
if (v___x_3167_ == 0)
{
lean_del_object(v___x_3165_);
v___y_3119_ = v___y_3153_;
v___y_3120_ = v___y_3160_;
v___y_3121_ = v___y_3159_;
v___y_3122_ = v___y_3161_;
v___y_3123_ = v___y_3150_;
v___y_3124_ = v___y_3157_;
v___y_3125_ = v___y_3156_;
v___y_3126_ = v___y_3152_;
v___y_3127_ = v___y_3151_;
v___y_3128_ = v___y_3158_;
v___y_3129_ = v___y_3155_;
v___y_3130_ = v___y_3154_;
goto v___jp_3118_;
}
else
{
lean_object* v___x_3168_; lean_object* v___x_3170_; 
v___x_3168_ = lean_box(v___y_3149_);
if (v_isShared_3166_ == 0)
{
lean_ctor_set(v___x_3165_, 0, v___x_3168_);
v___x_3170_ = v___x_3165_;
goto v_reusejp_3169_;
}
else
{
lean_object* v_reuseFailAlloc_3171_; 
v_reuseFailAlloc_3171_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3171_, 0, v___x_3168_);
v___x_3170_ = v_reuseFailAlloc_3171_;
goto v_reusejp_3169_;
}
v_reusejp_3169_:
{
return v___x_3170_;
}
}
}
}
else
{
return v___y_3162_;
}
}
v___jp_3173_:
{
lean_object* v___x_3196_; double v___x_3197_; double v___x_3198_; lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; 
v___x_3196_ = lean_io_get_num_heartbeats();
v___x_3197_ = lean_float_of_nat(v___y_3181_);
v___x_3198_ = lean_float_of_nat(v___x_3196_);
v___x_3199_ = lean_box_float(v___x_3197_);
v___x_3200_ = lean_box_float(v___x_3198_);
v___x_3201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3201_, 0, v___x_3199_);
lean_ctor_set(v___x_3201_, 1, v___x_3200_);
v___x_3202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3202_, 0, v_a_3195_);
lean_ctor_set(v___x_3202_, 1, v___x_3201_);
lean_inc_ref(v___y_3189_);
lean_inc(v___y_3177_);
v___x_3203_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_3177_, v___y_3188_, v___y_3189_, v___y_3186_, v___y_3191_, v___y_3176_, v___y_3174_, v___x_3202_, v___y_3193_, v___y_3192_, v___y_3194_, v___y_3178_, v___y_3187_, v___y_3185_, v___y_3180_, v___y_3179_, v___y_3190_, v___y_3184_, v___y_3183_);
v___y_3149_ = v___y_3175_;
v___y_3150_ = v___y_3178_;
v___y_3151_ = v___y_3179_;
v___y_3152_ = v___y_3180_;
v___y_3153_ = v___y_3182_;
v___y_3154_ = v___y_3183_;
v___y_3155_ = v___y_3184_;
v___y_3156_ = v___y_3185_;
v___y_3157_ = v___y_3187_;
v___y_3158_ = v___y_3190_;
v___y_3159_ = v___y_3192_;
v___y_3160_ = v___y_3193_;
v___y_3161_ = v___y_3194_;
v___y_3162_ = v___x_3203_;
goto v___jp_3148_;
}
v___jp_3204_:
{
lean_object* v___x_3227_; double v___x_3228_; double v___x_3229_; double v___x_3230_; double v___x_3231_; double v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; 
v___x_3227_ = lean_io_mono_nanos_now();
v___x_3228_ = lean_float_of_nat(v___y_3217_);
v___x_3229_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_3230_ = lean_float_div(v___x_3228_, v___x_3229_);
v___x_3231_ = lean_float_of_nat(v___x_3227_);
v___x_3232_ = lean_float_div(v___x_3231_, v___x_3229_);
v___x_3233_ = lean_box_float(v___x_3230_);
v___x_3234_ = lean_box_float(v___x_3232_);
v___x_3235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3235_, 0, v___x_3233_);
lean_ctor_set(v___x_3235_, 1, v___x_3234_);
v___x_3236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3236_, 0, v_a_3226_);
lean_ctor_set(v___x_3236_, 1, v___x_3235_);
lean_inc_ref(v___y_3220_);
lean_inc(v___y_3208_);
v___x_3237_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_3208_, v___y_3219_, v___y_3220_, v___y_3216_, v___y_3222_, v___y_3207_, v___y_3205_, v___x_3236_, v___y_3224_, v___y_3223_, v___y_3225_, v___y_3209_, v___y_3218_, v___y_3215_, v___y_3211_, v___y_3210_, v___y_3221_, v___y_3214_, v___y_3213_);
v___y_3149_ = v___y_3206_;
v___y_3150_ = v___y_3209_;
v___y_3151_ = v___y_3210_;
v___y_3152_ = v___y_3211_;
v___y_3153_ = v___y_3212_;
v___y_3154_ = v___y_3213_;
v___y_3155_ = v___y_3214_;
v___y_3156_ = v___y_3215_;
v___y_3157_ = v___y_3218_;
v___y_3158_ = v___y_3221_;
v___y_3159_ = v___y_3223_;
v___y_3160_ = v___y_3224_;
v___y_3161_ = v___y_3225_;
v___y_3162_ = v___x_3237_;
goto v___jp_3148_;
}
v___jp_3238_:
{
lean_object* v___x_3259_; lean_object* v_a_3260_; lean_object* v___x_3261_; uint8_t v___x_3262_; 
v___x_3259_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_3247_);
v_a_3260_ = lean_ctor_get(v___x_3259_, 0);
lean_inc(v_a_3260_);
lean_dec_ref(v___x_3259_);
v___x_3261_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3262_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_3250_, v___x_3261_);
if (v___x_3262_ == 0)
{
lean_object* v___x_3263_; lean_object* v___x_3264_; 
v___x_3263_ = lean_io_mono_nanos_now();
lean_inc(v___y_3247_);
lean_inc_ref(v___y_3248_);
lean_inc(v___y_3255_);
lean_inc_ref(v___y_3243_);
lean_inc(v___y_3245_);
lean_inc_ref(v___y_3249_);
lean_inc(v___y_3251_);
lean_inc_ref(v___y_3242_);
lean_inc(v___y_3258_);
lean_inc(v___y_3256_);
lean_inc_ref(v___y_3257_);
v___x_3264_ = lean_apply_12(v___y_3244_, v___y_3257_, v___y_3256_, v___y_3258_, v___y_3242_, v___y_3251_, v___y_3249_, v___y_3245_, v___y_3243_, v___y_3255_, v___y_3248_, v___y_3247_, lean_box(0));
if (lean_obj_tag(v___x_3264_) == 0)
{
lean_object* v_a_3265_; lean_object* v___x_3267_; uint8_t v_isShared_3268_; uint8_t v_isSharedCheck_3272_; 
v_a_3265_ = lean_ctor_get(v___x_3264_, 0);
v_isSharedCheck_3272_ = !lean_is_exclusive(v___x_3264_);
if (v_isSharedCheck_3272_ == 0)
{
v___x_3267_ = v___x_3264_;
v_isShared_3268_ = v_isSharedCheck_3272_;
goto v_resetjp_3266_;
}
else
{
lean_inc(v_a_3265_);
lean_dec(v___x_3264_);
v___x_3267_ = lean_box(0);
v_isShared_3268_ = v_isSharedCheck_3272_;
goto v_resetjp_3266_;
}
v_resetjp_3266_:
{
lean_object* v___x_3270_; 
if (v_isShared_3268_ == 0)
{
lean_ctor_set_tag(v___x_3267_, 1);
v___x_3270_ = v___x_3267_;
goto v_reusejp_3269_;
}
else
{
lean_object* v_reuseFailAlloc_3271_; 
v_reuseFailAlloc_3271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3271_, 0, v_a_3265_);
v___x_3270_ = v_reuseFailAlloc_3271_;
goto v_reusejp_3269_;
}
v_reusejp_3269_:
{
v___y_3205_ = v___y_3239_;
v___y_3206_ = v___y_3240_;
v___y_3207_ = v_a_3260_;
v___y_3208_ = v___y_3241_;
v___y_3209_ = v___y_3242_;
v___y_3210_ = v___y_3243_;
v___y_3211_ = v___y_3245_;
v___y_3212_ = v___y_3246_;
v___y_3213_ = v___y_3247_;
v___y_3214_ = v___y_3248_;
v___y_3215_ = v___y_3249_;
v___y_3216_ = v___y_3250_;
v___y_3217_ = v___x_3263_;
v___y_3218_ = v___y_3251_;
v___y_3219_ = v___y_3252_;
v___y_3220_ = v___y_3253_;
v___y_3221_ = v___y_3255_;
v___y_3222_ = v___y_3254_;
v___y_3223_ = v___y_3256_;
v___y_3224_ = v___y_3257_;
v___y_3225_ = v___y_3258_;
v_a_3226_ = v___x_3270_;
goto v___jp_3204_;
}
}
}
else
{
lean_object* v_a_3273_; lean_object* v___x_3275_; uint8_t v_isShared_3276_; uint8_t v_isSharedCheck_3280_; 
v_a_3273_ = lean_ctor_get(v___x_3264_, 0);
v_isSharedCheck_3280_ = !lean_is_exclusive(v___x_3264_);
if (v_isSharedCheck_3280_ == 0)
{
v___x_3275_ = v___x_3264_;
v_isShared_3276_ = v_isSharedCheck_3280_;
goto v_resetjp_3274_;
}
else
{
lean_inc(v_a_3273_);
lean_dec(v___x_3264_);
v___x_3275_ = lean_box(0);
v_isShared_3276_ = v_isSharedCheck_3280_;
goto v_resetjp_3274_;
}
v_resetjp_3274_:
{
lean_object* v___x_3278_; 
if (v_isShared_3276_ == 0)
{
lean_ctor_set_tag(v___x_3275_, 0);
v___x_3278_ = v___x_3275_;
goto v_reusejp_3277_;
}
else
{
lean_object* v_reuseFailAlloc_3279_; 
v_reuseFailAlloc_3279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3279_, 0, v_a_3273_);
v___x_3278_ = v_reuseFailAlloc_3279_;
goto v_reusejp_3277_;
}
v_reusejp_3277_:
{
v___y_3205_ = v___y_3239_;
v___y_3206_ = v___y_3240_;
v___y_3207_ = v_a_3260_;
v___y_3208_ = v___y_3241_;
v___y_3209_ = v___y_3242_;
v___y_3210_ = v___y_3243_;
v___y_3211_ = v___y_3245_;
v___y_3212_ = v___y_3246_;
v___y_3213_ = v___y_3247_;
v___y_3214_ = v___y_3248_;
v___y_3215_ = v___y_3249_;
v___y_3216_ = v___y_3250_;
v___y_3217_ = v___x_3263_;
v___y_3218_ = v___y_3251_;
v___y_3219_ = v___y_3252_;
v___y_3220_ = v___y_3253_;
v___y_3221_ = v___y_3255_;
v___y_3222_ = v___y_3254_;
v___y_3223_ = v___y_3256_;
v___y_3224_ = v___y_3257_;
v___y_3225_ = v___y_3258_;
v_a_3226_ = v___x_3278_;
goto v___jp_3204_;
}
}
}
}
else
{
lean_object* v___x_3281_; lean_object* v___x_3282_; 
v___x_3281_ = lean_io_get_num_heartbeats();
lean_inc(v___y_3247_);
lean_inc_ref(v___y_3248_);
lean_inc(v___y_3255_);
lean_inc_ref(v___y_3243_);
lean_inc(v___y_3245_);
lean_inc_ref(v___y_3249_);
lean_inc(v___y_3251_);
lean_inc_ref(v___y_3242_);
lean_inc(v___y_3258_);
lean_inc(v___y_3256_);
lean_inc_ref(v___y_3257_);
v___x_3282_ = lean_apply_12(v___y_3244_, v___y_3257_, v___y_3256_, v___y_3258_, v___y_3242_, v___y_3251_, v___y_3249_, v___y_3245_, v___y_3243_, v___y_3255_, v___y_3248_, v___y_3247_, lean_box(0));
if (lean_obj_tag(v___x_3282_) == 0)
{
lean_object* v_a_3283_; lean_object* v___x_3285_; uint8_t v_isShared_3286_; uint8_t v_isSharedCheck_3290_; 
v_a_3283_ = lean_ctor_get(v___x_3282_, 0);
v_isSharedCheck_3290_ = !lean_is_exclusive(v___x_3282_);
if (v_isSharedCheck_3290_ == 0)
{
v___x_3285_ = v___x_3282_;
v_isShared_3286_ = v_isSharedCheck_3290_;
goto v_resetjp_3284_;
}
else
{
lean_inc(v_a_3283_);
lean_dec(v___x_3282_);
v___x_3285_ = lean_box(0);
v_isShared_3286_ = v_isSharedCheck_3290_;
goto v_resetjp_3284_;
}
v_resetjp_3284_:
{
lean_object* v___x_3288_; 
if (v_isShared_3286_ == 0)
{
lean_ctor_set_tag(v___x_3285_, 1);
v___x_3288_ = v___x_3285_;
goto v_reusejp_3287_;
}
else
{
lean_object* v_reuseFailAlloc_3289_; 
v_reuseFailAlloc_3289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3289_, 0, v_a_3283_);
v___x_3288_ = v_reuseFailAlloc_3289_;
goto v_reusejp_3287_;
}
v_reusejp_3287_:
{
v___y_3174_ = v___y_3239_;
v___y_3175_ = v___y_3240_;
v___y_3176_ = v_a_3260_;
v___y_3177_ = v___y_3241_;
v___y_3178_ = v___y_3242_;
v___y_3179_ = v___y_3243_;
v___y_3180_ = v___y_3245_;
v___y_3181_ = v___x_3281_;
v___y_3182_ = v___y_3246_;
v___y_3183_ = v___y_3247_;
v___y_3184_ = v___y_3248_;
v___y_3185_ = v___y_3249_;
v___y_3186_ = v___y_3250_;
v___y_3187_ = v___y_3251_;
v___y_3188_ = v___y_3252_;
v___y_3189_ = v___y_3253_;
v___y_3190_ = v___y_3255_;
v___y_3191_ = v___y_3254_;
v___y_3192_ = v___y_3256_;
v___y_3193_ = v___y_3257_;
v___y_3194_ = v___y_3258_;
v_a_3195_ = v___x_3288_;
goto v___jp_3173_;
}
}
}
else
{
lean_object* v_a_3291_; lean_object* v___x_3293_; uint8_t v_isShared_3294_; uint8_t v_isSharedCheck_3298_; 
v_a_3291_ = lean_ctor_get(v___x_3282_, 0);
v_isSharedCheck_3298_ = !lean_is_exclusive(v___x_3282_);
if (v_isSharedCheck_3298_ == 0)
{
v___x_3293_ = v___x_3282_;
v_isShared_3294_ = v_isSharedCheck_3298_;
goto v_resetjp_3292_;
}
else
{
lean_inc(v_a_3291_);
lean_dec(v___x_3282_);
v___x_3293_ = lean_box(0);
v_isShared_3294_ = v_isSharedCheck_3298_;
goto v_resetjp_3292_;
}
v_resetjp_3292_:
{
lean_object* v___x_3296_; 
if (v_isShared_3294_ == 0)
{
lean_ctor_set_tag(v___x_3293_, 0);
v___x_3296_ = v___x_3293_;
goto v_reusejp_3295_;
}
else
{
lean_object* v_reuseFailAlloc_3297_; 
v_reuseFailAlloc_3297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3297_, 0, v_a_3291_);
v___x_3296_ = v_reuseFailAlloc_3297_;
goto v_reusejp_3295_;
}
v_reusejp_3295_:
{
v___y_3174_ = v___y_3239_;
v___y_3175_ = v___y_3240_;
v___y_3176_ = v_a_3260_;
v___y_3177_ = v___y_3241_;
v___y_3178_ = v___y_3242_;
v___y_3179_ = v___y_3243_;
v___y_3180_ = v___y_3245_;
v___y_3181_ = v___x_3281_;
v___y_3182_ = v___y_3246_;
v___y_3183_ = v___y_3247_;
v___y_3184_ = v___y_3248_;
v___y_3185_ = v___y_3249_;
v___y_3186_ = v___y_3250_;
v___y_3187_ = v___y_3251_;
v___y_3188_ = v___y_3252_;
v___y_3189_ = v___y_3253_;
v___y_3190_ = v___y_3255_;
v___y_3191_ = v___y_3254_;
v___y_3192_ = v___y_3256_;
v___y_3193_ = v___y_3257_;
v___y_3194_ = v___y_3258_;
v_a_3195_ = v___x_3296_;
goto v___jp_3173_;
}
}
}
}
}
v___jp_3299_:
{
lean_object* v___x_3312_; lean_object* v_toCold_3313_; lean_object* v_options_3314_; lean_object* v_name_3315_; lean_object* v_run_x27_3316_; lean_object* v_inheritedTraceOptions_3317_; uint8_t v_hasTrace_3318_; uint8_t v___x_3319_; 
v___x_3312_ = l_Lean_Meta_Tactic_BVDecide_Normalize_typeAnalysisPass;
v_toCold_3313_ = lean_ctor_get(v___y_3305_, 0);
v_options_3314_ = lean_ctor_get(v_toCold_3313_, 2);
v_name_3315_ = lean_ctor_get(v___x_3312_, 0);
v_run_x27_3316_ = lean_ctor_get(v___x_3312_, 1);
v_inheritedTraceOptions_3317_ = lean_ctor_get(v_toCold_3313_, 11);
v_hasTrace_3318_ = lean_ctor_get_uint8(v_options_3314_, sizeof(void*)*1);
v___x_3319_ = 1;
if (v_hasTrace_3318_ == 0)
{
lean_object* v___x_3320_; 
lean_inc_ref(v_run_x27_3316_);
lean_inc(v___y_3304_);
lean_inc_ref(v___y_3305_);
lean_inc(v___y_3308_);
lean_inc_ref(v___y_3301_);
lean_inc(v___y_3302_);
lean_inc_ref(v___y_3306_);
lean_inc(v___y_3307_);
lean_inc_ref(v___y_3300_);
lean_inc(v___y_3311_);
lean_inc(v___y_3309_);
lean_inc_ref(v___y_3310_);
v___x_3320_ = lean_apply_12(v_run_x27_3316_, v___y_3310_, v___y_3309_, v___y_3311_, v___y_3300_, v___y_3307_, v___y_3306_, v___y_3302_, v___y_3301_, v___y_3308_, v___y_3305_, v___y_3304_, lean_box(0));
v___y_3149_ = v___x_3319_;
v___y_3150_ = v___y_3300_;
v___y_3151_ = v___y_3301_;
v___y_3152_ = v___y_3302_;
v___y_3153_ = v___y_3303_;
v___y_3154_ = v___y_3304_;
v___y_3155_ = v___y_3305_;
v___y_3156_ = v___y_3306_;
v___y_3157_ = v___y_3307_;
v___y_3158_ = v___y_3308_;
v___y_3159_ = v___y_3309_;
v___y_3160_ = v___y_3310_;
v___y_3161_ = v___y_3311_;
v___y_3162_ = v___x_3320_;
goto v___jp_3148_;
}
else
{
lean_object* v___f_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; uint8_t v___x_3325_; 
lean_inc(v_name_3315_);
v___f_3321_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_3321_, 0, v_name_3315_);
v___x_3322_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_3323_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_3324_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_3325_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3317_, v_options_3314_, v___x_3324_);
if (v___x_3325_ == 0)
{
lean_object* v___x_3326_; uint8_t v___x_3327_; 
v___x_3326_ = l_Lean_trace_profiler;
v___x_3327_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_3314_, v___x_3326_);
if (v___x_3327_ == 0)
{
lean_object* v___x_3328_; 
lean_dec_ref(v___f_3321_);
lean_inc_ref(v_run_x27_3316_);
lean_inc(v___y_3304_);
lean_inc_ref(v___y_3305_);
lean_inc(v___y_3308_);
lean_inc_ref(v___y_3301_);
lean_inc(v___y_3302_);
lean_inc_ref(v___y_3306_);
lean_inc(v___y_3307_);
lean_inc_ref(v___y_3300_);
lean_inc(v___y_3311_);
lean_inc(v___y_3309_);
lean_inc_ref(v___y_3310_);
v___x_3328_ = lean_apply_12(v_run_x27_3316_, v___y_3310_, v___y_3309_, v___y_3311_, v___y_3300_, v___y_3307_, v___y_3306_, v___y_3302_, v___y_3301_, v___y_3308_, v___y_3305_, v___y_3304_, lean_box(0));
v___y_3149_ = v___x_3319_;
v___y_3150_ = v___y_3300_;
v___y_3151_ = v___y_3301_;
v___y_3152_ = v___y_3302_;
v___y_3153_ = v___y_3303_;
v___y_3154_ = v___y_3304_;
v___y_3155_ = v___y_3305_;
v___y_3156_ = v___y_3306_;
v___y_3157_ = v___y_3307_;
v___y_3158_ = v___y_3308_;
v___y_3159_ = v___y_3309_;
v___y_3160_ = v___y_3310_;
v___y_3161_ = v___y_3311_;
v___y_3162_ = v___x_3328_;
goto v___jp_3148_;
}
else
{
lean_inc_ref(v_run_x27_3316_);
v___y_3239_ = v___f_3321_;
v___y_3240_ = v___x_3319_;
v___y_3241_ = v___x_3322_;
v___y_3242_ = v___y_3300_;
v___y_3243_ = v___y_3301_;
v___y_3244_ = v_run_x27_3316_;
v___y_3245_ = v___y_3302_;
v___y_3246_ = v___y_3303_;
v___y_3247_ = v___y_3304_;
v___y_3248_ = v___y_3305_;
v___y_3249_ = v___y_3306_;
v___y_3250_ = v_options_3314_;
v___y_3251_ = v___y_3307_;
v___y_3252_ = v_hasTrace_3318_;
v___y_3253_ = v___x_3323_;
v___y_3254_ = v___x_3325_;
v___y_3255_ = v___y_3308_;
v___y_3256_ = v___y_3309_;
v___y_3257_ = v___y_3310_;
v___y_3258_ = v___y_3311_;
goto v___jp_3238_;
}
}
else
{
lean_inc_ref(v_run_x27_3316_);
v___y_3239_ = v___f_3321_;
v___y_3240_ = v___x_3319_;
v___y_3241_ = v___x_3322_;
v___y_3242_ = v___y_3300_;
v___y_3243_ = v___y_3301_;
v___y_3244_ = v_run_x27_3316_;
v___y_3245_ = v___y_3302_;
v___y_3246_ = v___y_3303_;
v___y_3247_ = v___y_3304_;
v___y_3248_ = v___y_3305_;
v___y_3249_ = v___y_3306_;
v___y_3250_ = v_options_3314_;
v___y_3251_ = v___y_3307_;
v___y_3252_ = v_hasTrace_3318_;
v___y_3253_ = v___x_3323_;
v___y_3254_ = v___x_3325_;
v___y_3255_ = v___y_3308_;
v___y_3256_ = v___y_3309_;
v___y_3257_ = v___y_3310_;
v___y_3258_ = v___y_3311_;
goto v___jp_3238_;
}
}
}
v___jp_3329_:
{
lean_object* v_config_3341_; uint8_t v_structures_3342_; 
v_config_3341_ = lean_ctor_get(v___y_3330_, 0);
v_structures_3342_ = lean_ctor_get_uint8(v_config_3341_, sizeof(void*)*3 + 5);
if (v_structures_3342_ == 0)
{
uint8_t v_enums_3343_; 
v_enums_3343_ = lean_ctor_get_uint8(v_config_3341_, sizeof(void*)*3 + 7);
if (v_enums_3343_ == 0)
{
v___y_3119_ = v_config_3341_;
v___y_3120_ = v___y_3330_;
v___y_3121_ = v___y_3331_;
v___y_3122_ = v___y_3332_;
v___y_3123_ = v___y_3333_;
v___y_3124_ = v___y_3334_;
v___y_3125_ = v___y_3335_;
v___y_3126_ = v___y_3336_;
v___y_3127_ = v___y_3337_;
v___y_3128_ = v___y_3338_;
v___y_3129_ = v___y_3339_;
v___y_3130_ = v___y_3340_;
goto v___jp_3118_;
}
else
{
v___y_3300_ = v___y_3333_;
v___y_3301_ = v___y_3337_;
v___y_3302_ = v___y_3336_;
v___y_3303_ = v_config_3341_;
v___y_3304_ = v___y_3340_;
v___y_3305_ = v___y_3339_;
v___y_3306_ = v___y_3335_;
v___y_3307_ = v___y_3334_;
v___y_3308_ = v___y_3338_;
v___y_3309_ = v___y_3331_;
v___y_3310_ = v___y_3330_;
v___y_3311_ = v___y_3332_;
goto v___jp_3299_;
}
}
else
{
v___y_3300_ = v___y_3333_;
v___y_3301_ = v___y_3337_;
v___y_3302_ = v___y_3336_;
v___y_3303_ = v_config_3341_;
v___y_3304_ = v___y_3340_;
v___y_3305_ = v___y_3339_;
v___y_3306_ = v___y_3335_;
v___y_3307_ = v___y_3334_;
v___y_3308_ = v___y_3338_;
v___y_3309_ = v___y_3331_;
v___y_3310_ = v___y_3330_;
v___y_3311_ = v___y_3332_;
goto v___jp_3299_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___boxed(lean_object* v_a_3361_, lean_object* v_a_3362_, lean_object* v_a_3363_, lean_object* v_a_3364_, lean_object* v_a_3365_, lean_object* v_a_3366_, lean_object* v_a_3367_, lean_object* v_a_3368_, lean_object* v_a_3369_, lean_object* v_a_3370_, lean_object* v_a_3371_, lean_object* v_a_3372_){
_start:
{
lean_object* v_res_3373_; 
v_res_3373_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline(v_a_3361_, v_a_3362_, v_a_3363_, v_a_3364_, v_a_3365_, v_a_3366_, v_a_3367_, v_a_3368_, v_a_3369_, v_a_3370_, v_a_3371_);
lean_dec(v_a_3371_);
lean_dec_ref(v_a_3370_);
lean_dec(v_a_3369_);
lean_dec_ref(v_a_3368_);
lean_dec(v_a_3367_);
lean_dec_ref(v_a_3366_);
lean_dec(v_a_3365_);
lean_dec_ref(v_a_3364_);
lean_dec(v_a_3363_);
lean_dec(v_a_3362_);
lean_dec_ref(v_a_3361_);
return v_res_3373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0(lean_object* v_____r_3374_, lean_object* v___y_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_, lean_object* v___y_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_){
_start:
{
lean_object* v___x_3387_; lean_object* v___x_3388_; 
v___x_3387_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___boxed), 12, 0);
v___x_3388_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg(v___x_3387_, v___y_3375_, v___y_3376_, v___y_3377_, v___y_3378_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_);
return v___x_3388_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0___boxed(lean_object* v_____r_3389_, lean_object* v___y_3390_, lean_object* v___y_3391_, lean_object* v___y_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_){
_start:
{
lean_object* v_res_3402_; 
v_res_3402_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0(v_____r_3389_, v___y_3390_, v___y_3391_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_, v___y_3397_, v___y_3398_, v___y_3399_, v___y_3400_);
lean_dec(v___y_3400_);
lean_dec_ref(v___y_3399_);
lean_dec(v___y_3398_);
lean_dec_ref(v___y_3397_);
lean_dec(v___y_3396_);
lean_dec_ref(v___y_3395_);
lean_dec(v___y_3394_);
lean_dec_ref(v___y_3393_);
lean_dec(v___y_3392_);
lean_dec(v___y_3391_);
lean_dec_ref(v___y_3390_);
return v_res_3402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(lean_object* v_hyps_x3f_3403_, lean_object* v___f_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_){
_start:
{
if (lean_obj_tag(v_hyps_x3f_3403_) == 1)
{
lean_object* v_val_3417_; lean_object* v___x_3418_; lean_object* v_caches_3419_; lean_object* v_typeAnalysis_3420_; lean_object* v_target_3421_; uint8_t v_didChange_3422_; lean_object* v_eprBvProblem_3423_; lean_object* v___x_3425_; uint8_t v_isShared_3426_; uint8_t v_isSharedCheck_3433_; 
v_val_3417_ = lean_ctor_get(v_hyps_x3f_3403_, 0);
v___x_3418_ = lean_st_ref_take(v___y_3406_);
v_caches_3419_ = lean_ctor_get(v___x_3418_, 0);
v_typeAnalysis_3420_ = lean_ctor_get(v___x_3418_, 1);
v_target_3421_ = lean_ctor_get(v___x_3418_, 2);
v_didChange_3422_ = lean_ctor_get_uint8(v___x_3418_, sizeof(void*)*5);
v_eprBvProblem_3423_ = lean_ctor_get(v___x_3418_, 4);
v_isSharedCheck_3433_ = !lean_is_exclusive(v___x_3418_);
if (v_isSharedCheck_3433_ == 0)
{
lean_object* v_unused_3434_; 
v_unused_3434_ = lean_ctor_get(v___x_3418_, 3);
lean_dec(v_unused_3434_);
v___x_3425_ = v___x_3418_;
v_isShared_3426_ = v_isSharedCheck_3433_;
goto v_resetjp_3424_;
}
else
{
lean_inc(v_eprBvProblem_3423_);
lean_inc(v_target_3421_);
lean_inc(v_typeAnalysis_3420_);
lean_inc(v_caches_3419_);
lean_dec(v___x_3418_);
v___x_3425_ = lean_box(0);
v_isShared_3426_ = v_isSharedCheck_3433_;
goto v_resetjp_3424_;
}
v_resetjp_3424_:
{
lean_object* v___x_3427_; lean_object* v___x_3429_; 
v___x_3427_ = lean_box(0);
lean_inc(v_val_3417_);
if (v_isShared_3426_ == 0)
{
lean_ctor_set(v___x_3425_, 3, v_val_3417_);
v___x_3429_ = v___x_3425_;
goto v_reusejp_3428_;
}
else
{
lean_object* v_reuseFailAlloc_3432_; 
v_reuseFailAlloc_3432_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3432_, 0, v_caches_3419_);
lean_ctor_set(v_reuseFailAlloc_3432_, 1, v_typeAnalysis_3420_);
lean_ctor_set(v_reuseFailAlloc_3432_, 2, v_target_3421_);
lean_ctor_set(v_reuseFailAlloc_3432_, 3, v_val_3417_);
lean_ctor_set(v_reuseFailAlloc_3432_, 4, v_eprBvProblem_3423_);
lean_ctor_set_uint8(v_reuseFailAlloc_3432_, sizeof(void*)*5, v_didChange_3422_);
v___x_3429_ = v_reuseFailAlloc_3432_;
goto v_reusejp_3428_;
}
v_reusejp_3428_:
{
lean_object* v___x_3430_; lean_object* v___x_3431_; 
v___x_3430_ = lean_st_ref_put(v___y_3406_, v___x_3429_);
lean_inc(v___y_3415_);
lean_inc_ref(v___y_3414_);
lean_inc(v___y_3413_);
lean_inc_ref(v___y_3412_);
lean_inc(v___y_3411_);
lean_inc_ref(v___y_3410_);
lean_inc(v___y_3409_);
lean_inc_ref(v___y_3408_);
lean_inc(v___y_3407_);
lean_inc(v___y_3406_);
lean_inc_ref(v___y_3405_);
v___x_3431_ = lean_apply_13(v___f_3404_, v___x_3427_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, lean_box(0));
return v___x_3431_;
}
}
}
else
{
lean_object* v___x_3435_; 
v___x_3435_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps(v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_);
if (lean_obj_tag(v___x_3435_) == 0)
{
lean_object* v_a_3436_; uint8_t v___x_3437_; 
v_a_3436_ = lean_ctor_get(v___x_3435_, 0);
v___x_3437_ = lean_unbox(v_a_3436_);
if (v___x_3437_ == 0)
{
lean_object* v___x_3438_; lean_object* v___x_3439_; 
lean_dec_ref_known(v___x_3435_, 1);
v___x_3438_ = lean_box(0);
lean_inc(v___y_3415_);
lean_inc_ref(v___y_3414_);
lean_inc(v___y_3413_);
lean_inc_ref(v___y_3412_);
lean_inc(v___y_3411_);
lean_inc_ref(v___y_3410_);
lean_inc(v___y_3409_);
lean_inc_ref(v___y_3408_);
lean_inc(v___y_3407_);
lean_inc(v___y_3406_);
lean_inc_ref(v___y_3405_);
v___x_3439_ = lean_apply_13(v___f_3404_, v___x_3438_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, lean_box(0));
return v___x_3439_;
}
else
{
lean_dec_ref(v___f_3404_);
return v___x_3435_;
}
}
else
{
lean_dec_ref(v___f_3404_);
return v___x_3435_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1___boxed(lean_object* v_hyps_x3f_3440_, lean_object* v___f_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_){
_start:
{
lean_object* v_res_3454_; 
v_res_3454_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3440_, v___f_3441_, v___y_3442_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_, v___y_3451_, v___y_3452_);
lean_dec(v___y_3452_);
lean_dec_ref(v___y_3451_);
lean_dec(v___y_3450_);
lean_dec_ref(v___y_3449_);
lean_dec(v___y_3448_);
lean_dec_ref(v___y_3447_);
lean_dec(v___y_3446_);
lean_dec_ref(v___y_3445_);
lean_dec(v___y_3444_);
lean_dec(v___y_3443_);
lean_dec_ref(v___y_3442_);
lean_dec(v_hyps_x3f_3440_);
return v_res_3454_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2(void){
_start:
{
lean_object* v___x_3458_; lean_object* v___x_3459_; 
v___x_3458_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__1));
v___x_3459_ = l_Lean_MessageData_ofFormat(v___x_3458_);
return v___x_3459_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2(lean_object* v_x_3460_, lean_object* v___y_3461_, lean_object* v___y_3462_, lean_object* v___y_3463_, lean_object* v___y_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_){
_start:
{
lean_object* v___x_3473_; lean_object* v___x_3474_; 
v___x_3473_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2);
v___x_3474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3474_, 0, v___x_3473_);
return v___x_3474_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___boxed(lean_object* v_x_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_){
_start:
{
lean_object* v_res_3488_; 
v_res_3488_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2(v_x_3475_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_, v___y_3480_, v___y_3481_, v___y_3482_, v___y_3483_, v___y_3484_, v___y_3485_, v___y_3486_);
lean_dec(v___y_3486_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3484_);
lean_dec_ref(v___y_3483_);
lean_dec(v___y_3482_);
lean_dec_ref(v___y_3481_);
lean_dec(v___y_3480_);
lean_dec_ref(v___y_3479_);
lean_dec(v___y_3478_);
lean_dec(v___y_3477_);
lean_dec_ref(v___y_3476_);
lean_dec_ref(v_x_3475_);
return v_res_3488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(lean_object* v_hyps_x3f_3491_, lean_object* v_a_3492_, lean_object* v_a_3493_, lean_object* v_a_3494_, lean_object* v_a_3495_, lean_object* v_a_3496_, lean_object* v_a_3497_, lean_object* v_a_3498_, lean_object* v_a_3499_, lean_object* v_a_3500_, lean_object* v_a_3501_, lean_object* v_a_3502_){
_start:
{
lean_object* v_toCold_3504_; lean_object* v_options_3505_; lean_object* v_inheritedTraceOptions_3506_; uint8_t v_hasTrace_3507_; lean_object* v___f_3508_; 
v_toCold_3504_ = lean_ctor_get(v_a_3501_, 0);
v_options_3505_ = lean_ctor_get(v_toCold_3504_, 2);
v_inheritedTraceOptions_3506_ = lean_ctor_get(v_toCold_3504_, 11);
v_hasTrace_3507_ = lean_ctor_get_uint8(v_options_3505_, sizeof(void*)*1);
v___f_3508_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__0));
if (v_hasTrace_3507_ == 0)
{
lean_object* v___x_3509_; 
v___x_3509_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3491_, v___f_3508_, v_a_3492_, v_a_3493_, v_a_3494_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_);
return v___x_3509_;
}
else
{
lean_object* v___f_3510_; lean_object* v___x_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; uint8_t v___x_3514_; lean_object* v___y_3516_; lean_object* v___y_3517_; lean_object* v_a_3518_; lean_object* v___y_3531_; lean_object* v___y_3532_; lean_object* v_a_3533_; 
v___f_3510_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__1));
v___x_3511_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_3512_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_3513_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_3514_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3506_, v_options_3505_, v___x_3513_);
if (v___x_3514_ == 0)
{
lean_object* v___x_3583_; uint8_t v___x_3584_; 
v___x_3583_ = l_Lean_trace_profiler;
v___x_3584_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_3505_, v___x_3583_);
if (v___x_3584_ == 0)
{
lean_object* v___x_3585_; 
v___x_3585_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3491_, v___f_3508_, v_a_3492_, v_a_3493_, v_a_3494_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_);
return v___x_3585_;
}
else
{
goto v___jp_3542_;
}
}
else
{
goto v___jp_3542_;
}
v___jp_3515_:
{
lean_object* v___x_3519_; double v___x_3520_; double v___x_3521_; double v___x_3522_; double v___x_3523_; double v___x_3524_; lean_object* v___x_3525_; lean_object* v___x_3526_; lean_object* v___x_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; 
v___x_3519_ = lean_io_mono_nanos_now();
v___x_3520_ = lean_float_of_nat(v___y_3517_);
v___x_3521_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_3522_ = lean_float_div(v___x_3520_, v___x_3521_);
v___x_3523_ = lean_float_of_nat(v___x_3519_);
v___x_3524_ = lean_float_div(v___x_3523_, v___x_3521_);
v___x_3525_ = lean_box_float(v___x_3522_);
v___x_3526_ = lean_box_float(v___x_3524_);
v___x_3527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3527_, 0, v___x_3525_);
lean_ctor_set(v___x_3527_, 1, v___x_3526_);
v___x_3528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3528_, 0, v_a_3518_);
lean_ctor_set(v___x_3528_, 1, v___x_3527_);
v___x_3529_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___x_3511_, v_hasTrace_3507_, v___x_3512_, v_options_3505_, v___x_3514_, v___y_3516_, v___f_3510_, v___x_3528_, v_a_3492_, v_a_3493_, v_a_3494_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_);
return v___x_3529_;
}
v___jp_3530_:
{
lean_object* v___x_3534_; double v___x_3535_; double v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; 
v___x_3534_ = lean_io_get_num_heartbeats();
v___x_3535_ = lean_float_of_nat(v___y_3532_);
v___x_3536_ = lean_float_of_nat(v___x_3534_);
v___x_3537_ = lean_box_float(v___x_3535_);
v___x_3538_ = lean_box_float(v___x_3536_);
v___x_3539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3539_, 0, v___x_3537_);
lean_ctor_set(v___x_3539_, 1, v___x_3538_);
v___x_3540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3540_, 0, v_a_3533_);
lean_ctor_set(v___x_3540_, 1, v___x_3539_);
v___x_3541_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___x_3511_, v_hasTrace_3507_, v___x_3512_, v_options_3505_, v___x_3514_, v___y_3531_, v___f_3510_, v___x_3540_, v_a_3492_, v_a_3493_, v_a_3494_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_);
return v___x_3541_;
}
v___jp_3542_:
{
lean_object* v___x_3543_; lean_object* v_a_3544_; lean_object* v___x_3545_; uint8_t v___x_3546_; 
v___x_3543_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v_a_3502_);
v_a_3544_ = lean_ctor_get(v___x_3543_, 0);
lean_inc(v_a_3544_);
lean_dec_ref(v___x_3543_);
v___x_3545_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3546_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_3505_, v___x_3545_);
if (v___x_3546_ == 0)
{
lean_object* v___x_3547_; lean_object* v___x_3548_; 
v___x_3547_ = lean_io_mono_nanos_now();
v___x_3548_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3491_, v___f_3508_, v_a_3492_, v_a_3493_, v_a_3494_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_);
if (lean_obj_tag(v___x_3548_) == 0)
{
lean_object* v_a_3549_; lean_object* v___x_3551_; uint8_t v_isShared_3552_; uint8_t v_isSharedCheck_3556_; 
v_a_3549_ = lean_ctor_get(v___x_3548_, 0);
v_isSharedCheck_3556_ = !lean_is_exclusive(v___x_3548_);
if (v_isSharedCheck_3556_ == 0)
{
v___x_3551_ = v___x_3548_;
v_isShared_3552_ = v_isSharedCheck_3556_;
goto v_resetjp_3550_;
}
else
{
lean_inc(v_a_3549_);
lean_dec(v___x_3548_);
v___x_3551_ = lean_box(0);
v_isShared_3552_ = v_isSharedCheck_3556_;
goto v_resetjp_3550_;
}
v_resetjp_3550_:
{
lean_object* v___x_3554_; 
if (v_isShared_3552_ == 0)
{
lean_ctor_set_tag(v___x_3551_, 1);
v___x_3554_ = v___x_3551_;
goto v_reusejp_3553_;
}
else
{
lean_object* v_reuseFailAlloc_3555_; 
v_reuseFailAlloc_3555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3555_, 0, v_a_3549_);
v___x_3554_ = v_reuseFailAlloc_3555_;
goto v_reusejp_3553_;
}
v_reusejp_3553_:
{
v___y_3516_ = v_a_3544_;
v___y_3517_ = v___x_3547_;
v_a_3518_ = v___x_3554_;
goto v___jp_3515_;
}
}
}
else
{
lean_object* v_a_3557_; lean_object* v___x_3559_; uint8_t v_isShared_3560_; uint8_t v_isSharedCheck_3564_; 
v_a_3557_ = lean_ctor_get(v___x_3548_, 0);
v_isSharedCheck_3564_ = !lean_is_exclusive(v___x_3548_);
if (v_isSharedCheck_3564_ == 0)
{
v___x_3559_ = v___x_3548_;
v_isShared_3560_ = v_isSharedCheck_3564_;
goto v_resetjp_3558_;
}
else
{
lean_inc(v_a_3557_);
lean_dec(v___x_3548_);
v___x_3559_ = lean_box(0);
v_isShared_3560_ = v_isSharedCheck_3564_;
goto v_resetjp_3558_;
}
v_resetjp_3558_:
{
lean_object* v___x_3562_; 
if (v_isShared_3560_ == 0)
{
lean_ctor_set_tag(v___x_3559_, 0);
v___x_3562_ = v___x_3559_;
goto v_reusejp_3561_;
}
else
{
lean_object* v_reuseFailAlloc_3563_; 
v_reuseFailAlloc_3563_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3563_, 0, v_a_3557_);
v___x_3562_ = v_reuseFailAlloc_3563_;
goto v_reusejp_3561_;
}
v_reusejp_3561_:
{
v___y_3516_ = v_a_3544_;
v___y_3517_ = v___x_3547_;
v_a_3518_ = v___x_3562_;
goto v___jp_3515_;
}
}
}
}
else
{
lean_object* v___x_3565_; lean_object* v___x_3566_; 
v___x_3565_ = lean_io_get_num_heartbeats();
v___x_3566_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3491_, v___f_3508_, v_a_3492_, v_a_3493_, v_a_3494_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_);
if (lean_obj_tag(v___x_3566_) == 0)
{
lean_object* v_a_3567_; lean_object* v___x_3569_; uint8_t v_isShared_3570_; uint8_t v_isSharedCheck_3574_; 
v_a_3567_ = lean_ctor_get(v___x_3566_, 0);
v_isSharedCheck_3574_ = !lean_is_exclusive(v___x_3566_);
if (v_isSharedCheck_3574_ == 0)
{
v___x_3569_ = v___x_3566_;
v_isShared_3570_ = v_isSharedCheck_3574_;
goto v_resetjp_3568_;
}
else
{
lean_inc(v_a_3567_);
lean_dec(v___x_3566_);
v___x_3569_ = lean_box(0);
v_isShared_3570_ = v_isSharedCheck_3574_;
goto v_resetjp_3568_;
}
v_resetjp_3568_:
{
lean_object* v___x_3572_; 
if (v_isShared_3570_ == 0)
{
lean_ctor_set_tag(v___x_3569_, 1);
v___x_3572_ = v___x_3569_;
goto v_reusejp_3571_;
}
else
{
lean_object* v_reuseFailAlloc_3573_; 
v_reuseFailAlloc_3573_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3573_, 0, v_a_3567_);
v___x_3572_ = v_reuseFailAlloc_3573_;
goto v_reusejp_3571_;
}
v_reusejp_3571_:
{
v___y_3531_ = v_a_3544_;
v___y_3532_ = v___x_3565_;
v_a_3533_ = v___x_3572_;
goto v___jp_3530_;
}
}
}
else
{
lean_object* v_a_3575_; lean_object* v___x_3577_; uint8_t v_isShared_3578_; uint8_t v_isSharedCheck_3582_; 
v_a_3575_ = lean_ctor_get(v___x_3566_, 0);
v_isSharedCheck_3582_ = !lean_is_exclusive(v___x_3566_);
if (v_isSharedCheck_3582_ == 0)
{
v___x_3577_ = v___x_3566_;
v_isShared_3578_ = v_isSharedCheck_3582_;
goto v_resetjp_3576_;
}
else
{
lean_inc(v_a_3575_);
lean_dec(v___x_3566_);
v___x_3577_ = lean_box(0);
v_isShared_3578_ = v_isSharedCheck_3582_;
goto v_resetjp_3576_;
}
v_resetjp_3576_:
{
lean_object* v___x_3580_; 
if (v_isShared_3578_ == 0)
{
lean_ctor_set_tag(v___x_3577_, 0);
v___x_3580_ = v___x_3577_;
goto v_reusejp_3579_;
}
else
{
lean_object* v_reuseFailAlloc_3581_; 
v_reuseFailAlloc_3581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3581_, 0, v_a_3575_);
v___x_3580_ = v_reuseFailAlloc_3581_;
goto v_reusejp_3579_;
}
v_reusejp_3579_:
{
v___y_3531_ = v_a_3544_;
v___y_3532_ = v___x_3565_;
v_a_3533_ = v___x_3580_;
goto v___jp_3530_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___boxed(lean_object* v_hyps_x3f_3586_, lean_object* v_a_3587_, lean_object* v_a_3588_, lean_object* v_a_3589_, lean_object* v_a_3590_, lean_object* v_a_3591_, lean_object* v_a_3592_, lean_object* v_a_3593_, lean_object* v_a_3594_, lean_object* v_a_3595_, lean_object* v_a_3596_, lean_object* v_a_3597_, lean_object* v_a_3598_){
_start:
{
lean_object* v_res_3599_; 
v_res_3599_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(v_hyps_x3f_3586_, v_a_3587_, v_a_3588_, v_a_3589_, v_a_3590_, v_a_3591_, v_a_3592_, v_a_3593_, v_a_3594_, v_a_3595_, v_a_3596_, v_a_3597_);
lean_dec(v_a_3597_);
lean_dec_ref(v_a_3596_);
lean_dec(v_a_3595_);
lean_dec_ref(v_a_3594_);
lean_dec(v_a_3593_);
lean_dec_ref(v_a_3592_);
lean_dec(v_a_3591_);
lean_dec_ref(v_a_3590_);
lean_dec(v_a_3589_);
lean_dec(v_a_3588_);
lean_dec_ref(v_a_3587_);
lean_dec(v_hyps_x3f_3586_);
return v_res_3599_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_ApplyControlFlow(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Rewrite(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_AndFlatten(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_AC(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Structures(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_IntToBitVec(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Enums(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_TypeAnalysis(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_ShortCircuit(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Reduction(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_EPR_Pass(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AbstractS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Intro(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Grind(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_BVDecide_Types(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_ApplyControlFlow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_AndFlatten(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_AC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Structures(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_IntToBitVec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Enums(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_TypeAnalysis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_ShortCircuit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Reduction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_EPR_Pass(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AbstractS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_BVDecide_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_Normalize(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_ApplyControlFlow(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_Simproc(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_Rewrite(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_AndFlatten(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_AC(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_Structures(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_IntToBitVec(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_Enums(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_TypeAnalysis(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_ShortCircuit(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_Reduction(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_EPR_Pass(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AbstractS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Intro(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Grind(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_BVDecide_Types(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_ApplyControlFlow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_AndFlatten(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_EmbeddedConstraint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_AC(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_Structures(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_IntToBitVec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_Enums(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_TypeAnalysis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_ShortCircuit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_Reduction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_EPR_Pass(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AbstractS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_BVDecide_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_Normalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_Normalize(builtin);
}
#ifdef __cplusplus
}
#endif
