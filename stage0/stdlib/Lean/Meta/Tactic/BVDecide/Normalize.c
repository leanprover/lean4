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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_get_num_heartbeats();
double lean_float_of_nat(lean_object*);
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
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_BVDecide_getCaches___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isTrue(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkForallFVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Normalizing quantified facts"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___boxed(lean_object**);
static const lean_array_object l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___boxed(lean_object**);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Running pass: "};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Preprocessing goal"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__0_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg(lean_object* v_a_16_){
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
uint8_t v_tag_24_; 
v_tag_24_ = 0;
struct lean_results_1 _res = {v_passPipeline_23_, v_tag_24_};
return _res;
}
else
{
lean_object* v___x_25_; lean_object* v___x_26_; uint8_t v_tag_27_; 
v___x_25_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg___closed__0);
v___x_26_ = l_List_appendTR___redArg(v_passPipeline_23_, v___x_25_);
v_tag_27_ = 0;
struct lean_results_1 _res = {v___x_26_, v_tag_27_};
return _res;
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
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg(v_a_34_);
v_res_36_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_36_, 0, _res.v0);
}
lean_dec_ref(v_a_34_);
return v_res_36_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline(lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_){
_start:
{
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg(v_a_37_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___boxed(lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_){
_start:
{
lean_object* v_res_63_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline(v_a_51_, v_a_52_, v_a_53_, v_a_54_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_);
v_res_63_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_63_, 0, _res.v0);
}
lean_dec(v_a_61_);
lean_dec_ref(v_a_60_);
lean_dec(v_a_59_);
lean_dec_ref(v_a_58_);
lean_dec(v_a_57_);
lean_dec_ref(v_a_56_);
lean_dec(v_a_55_);
lean_dec_ref(v_a_54_);
lean_dec(v_a_53_);
lean_dec(v_a_52_);
lean_dec_ref(v_a_51_);
return v_res_63_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg___lam__0(lean_object* v_x_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_){
_start:
{
lean_object* v___x_75_; 
lean_inc(v___y_69_);
lean_inc_ref(v___y_68_);
lean_inc(v___y_67_);
lean_inc_ref(v___y_66_);
lean_inc(v___y_65_);
v___x_75_ = lean_apply_10(v_x_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_, v___y_71_, v___y_72_, v___y_73_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_75_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_75_);
lean_dec_ref(v___x_75_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg___lam__0___boxed(lean_object* v_x_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_){
_start:
{
lean_object* v_res_87_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg___lam__0(v_x_76_, v___y_77_, v___y_78_, v___y_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_, v___y_84_, v___y_85_);
v_res_87_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_87_, 0, _res.v0);
}
lean_dec(v___y_81_);
lean_dec_ref(v___y_80_);
lean_dec(v___y_79_);
lean_dec_ref(v___y_78_);
lean_dec(v___y_77_);
return v_res_87_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg(lean_object* v_mvarId_88_, lean_object* v_x_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
lean_object* v___f_100_; lean_object* v___y_101_; uint8_t v___y_102_; 
lean_inc(v___y_94_);
lean_inc_ref(v___y_93_);
lean_inc(v___y_92_);
lean_inc_ref(v___y_91_);
lean_inc(v___y_90_);
v___f_100_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_100_, 0, v_x_89_);
lean_closure_set(v___f_100_, 1, v___y_90_);
lean_closure_set(v___f_100_, 2, v___y_91_);
lean_closure_set(v___f_100_, 3, v___y_92_);
lean_closure_set(v___f_100_, 4, v___y_93_);
lean_closure_set(v___f_100_, 5, v___y_94_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_88_, v___f_100_, v___y_95_, v___y_96_, v___y_97_, v___y_98_);
v___y_101_ = _res.v0;
v___y_102_ = _res.v1;
}
if (v___y_102_ == 0)
{
struct lean_results_1 _res = {v___y_101_, v___y_102_};
return _res;
}
else
{
uint8_t v_tag_103_; 
v_tag_103_ = 1;
struct lean_results_1 _res = {v___y_101_, v_tag_103_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg___boxed(lean_object* v_mvarId_104_, lean_object* v_x_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_){
_start:
{
lean_object* v_res_116_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg(v_mvarId_104_, v_x_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_, v___y_112_, v___y_113_, v___y_114_);
v_res_116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_116_, 0, _res.v0);
}
lean_dec(v___y_114_);
lean_dec_ref(v___y_113_);
lean_dec(v___y_112_);
lean_dec_ref(v___y_111_);
lean_dec(v___y_110_);
lean_dec_ref(v___y_109_);
lean_dec(v___y_108_);
lean_dec_ref(v___y_107_);
lean_dec(v___y_106_);
return v_res_116_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0(lean_object* v_00_u03b1_117_, lean_object* v_mvarId_118_, lean_object* v_x_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg(v_mvarId_118_, v_x_119_, v___y_120_, v___y_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_, v___y_126_, v___y_127_, v___y_128_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___boxed(lean_object* v_00_u03b1_132_, lean_object* v_mvarId_133_, lean_object* v_x_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_){
_start:
{
lean_object* v_res_145_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0(v_00_u03b1_132_, v_mvarId_133_, v_x_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_, v___y_139_, v___y_140_, v___y_141_, v___y_142_, v___y_143_);
v_res_145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_145_, 0, _res.v0);
}
lean_dec(v___y_143_);
lean_dec_ref(v___y_142_);
lean_dec(v___y_141_);
lean_dec_ref(v___y_140_);
lean_dec(v___y_139_);
lean_dec_ref(v___y_138_);
lean_dec(v___y_137_);
lean_dec_ref(v___y_136_);
lean_dec(v___y_135_);
return v_res_145_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__0(lean_object* v_caches_146_, lean_object* v_x_147_){
_start:
{
lean_inc_ref(v_caches_146_);
return v_caches_146_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__0___boxed(lean_object* v_caches_148_, lean_object* v_x_149_){
_start:
{
lean_object* v_res_150_; 
v_res_150_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__0(v_caches_148_, v_x_149_);
lean_dec_ref(v_x_149_);
lean_dec_ref(v_caches_148_);
return v_res_150_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__1(lean_object* v_goal_151_, lean_object* v___f_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_){
_start:
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___y_165_; uint8_t v___y_166_; 
v___x_163_ = lean_st_mk_ref(v_goal_151_);
v___x_164_ = l_Lean_Meta_Grind_BVDecide_bvExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_164_, v___f_152_, v___x_163_);
v___y_165_ = _res.v0;
v___y_166_ = _res.v1;
}
if (v___y_166_ == 0)
{
lean_object* v___x_167_; lean_object* v___x_168_; uint8_t v_tag_169_; 
v___x_167_ = lean_st_ref_get(v___x_163_);
lean_dec(v___x_163_);
v___x_168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_168_, 0, v___y_165_);
lean_ctor_set(v___x_168_, 1, v___x_167_);
v_tag_169_ = 0;
struct lean_results_1 _res = {v___x_168_, v_tag_169_};
return _res;
}
else
{
uint8_t v_tag_170_; 
lean_dec(v___x_163_);
v_tag_170_ = 1;
struct lean_results_1 _res = {v___y_165_, v_tag_170_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__1___boxed(lean_object* v_goal_171_, lean_object* v___f_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_){
_start:
{
lean_object* v_res_183_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__1(v_goal_171_, v___f_172_, v___y_173_, v___y_174_, v___y_175_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_);
v_res_183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_183_, 0, _res.v0);
}
lean_dec(v___y_181_);
lean_dec_ref(v___y_180_);
lean_dec(v___y_179_);
lean_dec_ref(v___y_178_);
lean_dec(v___y_177_);
lean_dec_ref(v___y_176_);
lean_dec(v___y_175_);
lean_dec_ref(v___y_174_);
lean_dec(v___y_173_);
return v_res_183_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__2(lean_object* v_goal_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_){
_start:
{
lean_object* v___x_195_; lean_object* v___y_196_; uint8_t v___y_197_; 
v___x_195_ = lean_st_mk_ref(v_goal_184_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_BVDecide_getCaches___redArg(v___x_195_, v___y_192_);
v___y_196_ = _res.v0;
v___y_197_ = _res.v1;
}
if (v___y_197_ == 0)
{
lean_object* v___x_198_; lean_object* v___x_199_; uint8_t v_tag_200_; 
v___x_198_ = lean_st_ref_get(v___x_195_);
lean_dec(v___x_195_);
v___x_199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_199_, 0, v___y_196_);
lean_ctor_set(v___x_199_, 1, v___x_198_);
v_tag_200_ = 0;
struct lean_results_1 _res = {v___x_199_, v_tag_200_};
return _res;
}
else
{
uint8_t v_tag_201_; 
lean_dec(v___x_195_);
v_tag_201_ = 1;
struct lean_results_1 _res = {v___y_196_, v_tag_201_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__2___boxed(lean_object* v_goal_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_){
_start:
{
lean_object* v_res_213_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__2(v_goal_202_, v___y_203_, v___y_204_, v___y_205_, v___y_206_, v___y_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_);
v_res_213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_213_, 0, _res.v0);
}
lean_dec(v___y_211_);
lean_dec_ref(v___y_210_);
lean_dec(v___y_209_);
lean_dec_ref(v___y_208_);
lean_dec(v___y_207_);
lean_dec_ref(v___y_206_);
lean_dec(v___y_205_);
lean_dec_ref(v___y_204_);
lean_dec(v___y_203_);
return v_res_213_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg(lean_object* v_x_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_){
_start:
{
lean_object* v___y_228_; lean_object* v___y_229_; lean_object* v___y_230_; lean_object* v___y_231_; lean_object* v___y_232_; lean_object* v___y_233_; lean_object* v___y_234_; lean_object* v___y_235_; lean_object* v___y_236_; lean_object* v___y_237_; lean_object* v___y_238_; lean_object* v___x_279_; lean_object* v_target_280_; 
v___x_279_ = lean_st_ref_get(v_a_216_);
v_target_280_ = lean_ctor_get(v___x_279_, 2);
lean_inc_ref(v_target_280_);
lean_dec(v___x_279_);
if (lean_ptr_tag(v_target_280_) == 2)
{
lean_object* v_goal_281_; lean_object* v___x_283_; uint8_t v_isShared_284_; uint8_t v_isSharedCheck_325_; 
v_goal_281_ = lean_ctor_get(v_target_280_, 0);
v_isSharedCheck_325_ = !lean_is_exclusive(v_target_280_);
if (v_isSharedCheck_325_ == 0)
{
v___x_283_ = v_target_280_;
v_isShared_284_ = v_isSharedCheck_325_;
goto v_resetjp_282_;
}
else
{
lean_inc(v_goal_281_);
lean_dec(v_target_280_);
v___x_283_ = lean_box(0);
v_isShared_284_ = v_isSharedCheck_325_;
goto v_resetjp_282_;
}
v_resetjp_282_:
{
lean_object* v_mvarId_285_; lean_object* v___f_286_; lean_object* v___y_287_; uint8_t v___y_288_; 
v_mvarId_285_ = lean_ctor_get(v_goal_281_, 1);
lean_inc(v_mvarId_285_);
v___f_286_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__2___boxed), 11, 1);
lean_closure_set(v___f_286_, 0, v_goal_281_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg(v_mvarId_285_, v___f_286_, v_a_217_, v_a_218_, v_a_219_, v_a_220_, v_a_221_, v_a_222_, v_a_223_, v_a_224_, v_a_225_);
v___y_287_ = _res.v0;
v___y_288_ = _res.v1;
}
if (v___y_288_ == 0)
{
lean_object* v_fst_289_; lean_object* v_snd_290_; lean_object* v___x_292_; 
v_fst_289_ = lean_ctor_get(v___y_287_, 0);
lean_inc(v_fst_289_);
v_snd_290_ = lean_ctor_get(v___y_287_, 1);
lean_inc(v_snd_290_);
lean_dec(v___y_287_);
if (v_isShared_284_ == 0)
{
lean_ctor_set(v___x_283_, 0, v_snd_290_);
v___x_292_ = v___x_283_;
goto v_reusejp_291_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v_snd_290_);
v___x_292_ = v_reuseFailAlloc_323_;
goto v_reusejp_291_;
}
v_reusejp_291_:
{
lean_object* v___x_293_; lean_object* v_caches_294_; lean_object* v_typeAnalysis_295_; lean_object* v_hypotheses_296_; uint8_t v_didChange_297_; lean_object* v_eprBvProblem_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_321_; 
v___x_293_ = lean_st_ref_take(v_a_216_);
v_caches_294_ = lean_ctor_get(v___x_293_, 0);
v_typeAnalysis_295_ = lean_ctor_get(v___x_293_, 1);
v_hypotheses_296_ = lean_ctor_get(v___x_293_, 3);
v_didChange_297_ = lean_ctor_get_uint8(v___x_293_, sizeof(void*)*5);
v_eprBvProblem_298_ = lean_ctor_get(v___x_293_, 4);
v_isSharedCheck_321_ = !lean_is_exclusive(v___x_293_);
if (v_isSharedCheck_321_ == 0)
{
lean_object* v_unused_322_; 
v_unused_322_ = lean_ctor_get(v___x_293_, 2);
lean_dec(v_unused_322_);
v___x_300_ = v___x_293_;
v_isShared_301_ = v_isSharedCheck_321_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_eprBvProblem_298_);
lean_inc(v_hypotheses_296_);
lean_inc(v_typeAnalysis_295_);
lean_inc(v_caches_294_);
lean_dec(v___x_293_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_321_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
lean_object* v___x_303_; 
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 2, v___x_292_);
v___x_303_ = v___x_300_;
goto v_reusejp_302_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v_caches_294_);
lean_ctor_set(v_reuseFailAlloc_320_, 1, v_typeAnalysis_295_);
lean_ctor_set(v_reuseFailAlloc_320_, 2, v___x_292_);
lean_ctor_set(v_reuseFailAlloc_320_, 3, v_hypotheses_296_);
lean_ctor_set(v_reuseFailAlloc_320_, 4, v_eprBvProblem_298_);
lean_ctor_set_uint8(v_reuseFailAlloc_320_, sizeof(void*)*5, v_didChange_297_);
v___x_303_ = v_reuseFailAlloc_320_;
goto v_reusejp_302_;
}
v_reusejp_302_:
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v_typeAnalysis_306_; lean_object* v_target_307_; lean_object* v_hypotheses_308_; uint8_t v_didChange_309_; lean_object* v_eprBvProblem_310_; lean_object* v___x_312_; uint8_t v_isShared_313_; uint8_t v_isSharedCheck_318_; 
v___x_304_ = lean_st_ref_put(v_a_216_, v___x_303_);
v___x_305_ = lean_st_ref_take(v_a_216_);
v_typeAnalysis_306_ = lean_ctor_get(v___x_305_, 1);
v_target_307_ = lean_ctor_get(v___x_305_, 2);
v_hypotheses_308_ = lean_ctor_get(v___x_305_, 3);
v_didChange_309_ = lean_ctor_get_uint8(v___x_305_, sizeof(void*)*5);
v_eprBvProblem_310_ = lean_ctor_get(v___x_305_, 4);
v_isSharedCheck_318_ = !lean_is_exclusive(v___x_305_);
if (v_isSharedCheck_318_ == 0)
{
lean_object* v_unused_319_; 
v_unused_319_ = lean_ctor_get(v___x_305_, 0);
lean_dec(v_unused_319_);
v___x_312_ = v___x_305_;
v_isShared_313_ = v_isSharedCheck_318_;
goto v_resetjp_311_;
}
else
{
lean_inc(v_eprBvProblem_310_);
lean_inc(v_hypotheses_308_);
lean_inc(v_target_307_);
lean_inc(v_typeAnalysis_306_);
lean_dec(v___x_305_);
v___x_312_ = lean_box(0);
v_isShared_313_ = v_isSharedCheck_318_;
goto v_resetjp_311_;
}
v_resetjp_311_:
{
lean_object* v___x_315_; 
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 0, v_fst_289_);
v___x_315_ = v___x_312_;
goto v_reusejp_314_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v_fst_289_);
lean_ctor_set(v_reuseFailAlloc_317_, 1, v_typeAnalysis_306_);
lean_ctor_set(v_reuseFailAlloc_317_, 2, v_target_307_);
lean_ctor_set(v_reuseFailAlloc_317_, 3, v_hypotheses_308_);
lean_ctor_set(v_reuseFailAlloc_317_, 4, v_eprBvProblem_310_);
lean_ctor_set_uint8(v_reuseFailAlloc_317_, sizeof(void*)*5, v_didChange_309_);
v___x_315_ = v_reuseFailAlloc_317_;
goto v_reusejp_314_;
}
v_reusejp_314_:
{
lean_object* v___x_316_; 
v___x_316_ = lean_st_ref_put(v_a_216_, v___x_315_);
v___y_228_ = v_a_215_;
v___y_229_ = v_a_216_;
v___y_230_ = v_a_217_;
v___y_231_ = v_a_218_;
v___y_232_ = v_a_219_;
v___y_233_ = v_a_220_;
v___y_234_ = v_a_221_;
v___y_235_ = v_a_222_;
v___y_236_ = v_a_223_;
v___y_237_ = v_a_224_;
v___y_238_ = v_a_225_;
goto v___jp_227_;
}
}
}
}
}
}
else
{
uint8_t v_tag_324_; 
lean_del_object(v___x_283_);
lean_dec_ref(v_x_214_);
v_tag_324_ = 1;
struct lean_results_1 _res = {v___y_287_, v_tag_324_};
return _res;
}
}
}
else
{
lean_dec_ref(v_target_280_);
v___y_228_ = v_a_215_;
v___y_229_ = v_a_216_;
v___y_230_ = v_a_217_;
v___y_231_ = v_a_218_;
v___y_232_ = v_a_219_;
v___y_233_ = v_a_220_;
v___y_234_ = v_a_221_;
v___y_235_ = v_a_222_;
v___y_236_ = v_a_223_;
v___y_237_ = v_a_224_;
v___y_238_ = v_a_225_;
goto v___jp_227_;
}
v___jp_227_:
{
lean_object* v___x_239_; 
lean_inc(v___y_238_);
lean_inc_ref(v___y_237_);
lean_inc(v___y_236_);
lean_inc_ref(v___y_235_);
lean_inc(v___y_234_);
lean_inc_ref(v___y_233_);
lean_inc(v___y_232_);
lean_inc_ref(v___y_231_);
lean_inc(v___y_230_);
lean_inc(v___y_229_);
lean_inc_ref(v___y_228_);
v___x_239_ = lean_apply_12(v_x_214_, v___y_228_, v___y_229_, v___y_230_, v___y_231_, v___y_232_, v___y_233_, v___y_234_, v___y_235_, v___y_236_, v___y_237_, v___y_238_, lean_box(0));
if (lean_ptr_tag(v___x_239_) == 0)
{
lean_object* v_a_240_; lean_object* v_mode_241_; uint8_t v___x_242_; 
v_a_240_ = lean_ctor_get(v___x_239_, 0);
lean_inc(v_a_240_);
v_mode_241_ = lean_ctor_get(v___y_228_, 1);
v___x_242_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_isPush(v_mode_241_);
if (v___x_242_ == 0)
{
lean_dec(v_a_240_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_239_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_239_);
lean_dec_ref(v___x_239_);
return _res;
}
else
{
lean_object* v___x_243_; lean_object* v_caches_244_; lean_object* v___f_245_; lean_object* v___x_246_; lean_object* v_target_247_; 
lean_dec_ref_known(v___x_239_, 1);
v___x_243_ = lean_st_ref_get(v___y_229_);
v_caches_244_ = lean_ctor_get(v___x_243_, 0);
lean_inc_ref(v_caches_244_);
lean_dec(v___x_243_);
v___f_245_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_245_, 0, v_caches_244_);
v___x_246_ = lean_st_ref_get(v___y_229_);
v_target_247_ = lean_ctor_get(v___x_246_, 2);
lean_inc_ref(v_target_247_);
lean_dec(v___x_246_);
if (lean_ptr_tag(v_target_247_) == 2)
{
lean_object* v_goal_248_; lean_object* v___x_250_; uint8_t v_isShared_251_; uint8_t v_isSharedCheck_277_; 
v_goal_248_ = lean_ctor_get(v_target_247_, 0);
v_isSharedCheck_277_ = !lean_is_exclusive(v_target_247_);
if (v_isSharedCheck_277_ == 0)
{
v___x_250_ = v_target_247_;
v_isShared_251_ = v_isSharedCheck_277_;
goto v_resetjp_249_;
}
else
{
lean_inc(v_goal_248_);
lean_dec(v_target_247_);
v___x_250_ = lean_box(0);
v_isShared_251_ = v_isSharedCheck_277_;
goto v_resetjp_249_;
}
v_resetjp_249_:
{
lean_object* v_mvarId_252_; lean_object* v___f_253_; lean_object* v___y_254_; uint8_t v___y_255_; 
v_mvarId_252_ = lean_ctor_get(v_goal_248_, 1);
lean_inc(v_mvarId_252_);
v___f_253_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___lam__1___boxed), 12, 2);
lean_closure_set(v___f_253_, 0, v_goal_248_);
lean_closure_set(v___f_253_, 1, v___f_245_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches_spec__0___redArg(v_mvarId_252_, v___f_253_, v___y_230_, v___y_231_, v___y_232_, v___y_233_, v___y_234_, v___y_235_, v___y_236_, v___y_237_, v___y_238_);
v___y_254_ = _res.v0;
v___y_255_ = _res.v1;
}
if (v___y_255_ == 0)
{
lean_object* v_snd_256_; lean_object* v___x_258_; 
v_snd_256_ = lean_ctor_get(v___y_254_, 1);
lean_inc(v_snd_256_);
lean_dec(v___y_254_);
if (v_isShared_251_ == 0)
{
lean_ctor_set(v___x_250_, 0, v_snd_256_);
v___x_258_ = v___x_250_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_275_; 
v_reuseFailAlloc_275_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_275_, 0, v_snd_256_);
v___x_258_ = v_reuseFailAlloc_275_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
lean_object* v___x_259_; lean_object* v_caches_260_; lean_object* v_typeAnalysis_261_; lean_object* v_hypotheses_262_; uint8_t v_didChange_263_; lean_object* v_eprBvProblem_264_; lean_object* v___x_266_; uint8_t v_isShared_267_; uint8_t v_isSharedCheck_273_; 
v___x_259_ = lean_st_ref_take(v___y_229_);
v_caches_260_ = lean_ctor_get(v___x_259_, 0);
v_typeAnalysis_261_ = lean_ctor_get(v___x_259_, 1);
v_hypotheses_262_ = lean_ctor_get(v___x_259_, 3);
v_didChange_263_ = lean_ctor_get_uint8(v___x_259_, sizeof(void*)*5);
v_eprBvProblem_264_ = lean_ctor_get(v___x_259_, 4);
v_isSharedCheck_273_ = !lean_is_exclusive(v___x_259_);
if (v_isSharedCheck_273_ == 0)
{
lean_object* v_unused_274_; 
v_unused_274_ = lean_ctor_get(v___x_259_, 2);
lean_dec(v_unused_274_);
v___x_266_ = v___x_259_;
v_isShared_267_ = v_isSharedCheck_273_;
goto v_resetjp_265_;
}
else
{
lean_inc(v_eprBvProblem_264_);
lean_inc(v_hypotheses_262_);
lean_inc(v_typeAnalysis_261_);
lean_inc(v_caches_260_);
lean_dec(v___x_259_);
v___x_266_ = lean_box(0);
v_isShared_267_ = v_isSharedCheck_273_;
goto v_resetjp_265_;
}
v_resetjp_265_:
{
lean_object* v___x_269_; 
if (v_isShared_267_ == 0)
{
lean_ctor_set(v___x_266_, 2, v___x_258_);
v___x_269_ = v___x_266_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v_caches_260_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v_typeAnalysis_261_);
lean_ctor_set(v_reuseFailAlloc_272_, 2, v___x_258_);
lean_ctor_set(v_reuseFailAlloc_272_, 3, v_hypotheses_262_);
lean_ctor_set(v_reuseFailAlloc_272_, 4, v_eprBvProblem_264_);
lean_ctor_set_uint8(v_reuseFailAlloc_272_, sizeof(void*)*5, v_didChange_263_);
v___x_269_ = v_reuseFailAlloc_272_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
lean_object* v___x_270_; uint8_t v_tag_271_; 
v___x_270_ = lean_st_ref_put(v___y_229_, v___x_269_);
v_tag_271_ = 0;
struct lean_results_1 _res = {v_a_240_, v_tag_271_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_276_; 
lean_del_object(v___x_250_);
lean_dec(v_a_240_);
v_tag_276_ = 1;
struct lean_results_1 _res = {v___y_254_, v_tag_276_};
return _res;
}
}
}
else
{
uint8_t v_tag_278_; 
lean_dec_ref(v_target_247_);
lean_dec_ref(v___f_245_);
v_tag_278_ = 0;
struct lean_results_1 _res = {v_a_240_, v_tag_278_};
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_239_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_239_);
lean_dec_ref(v___x_239_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg___boxed(lean_object* v_x_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_){
_start:
{
lean_object* v_res_339_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg(v_x_326_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_);
v_res_339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_339_, 0, _res.v0);
}
lean_dec(v_a_337_);
lean_dec_ref(v_a_336_);
lean_dec(v_a_335_);
lean_dec_ref(v_a_334_);
lean_dec(v_a_333_);
lean_dec_ref(v_a_332_);
lean_dec(v_a_331_);
lean_dec_ref(v_a_330_);
lean_dec(v_a_329_);
lean_dec(v_a_328_);
lean_dec_ref(v_a_327_);
return v_res_339_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches(lean_object* v_00_u03b1_340_, lean_object* v_x_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_){
_start:
{
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg(v_x_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_, v_a_349_, v_a_350_, v_a_351_, v_a_352_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___boxed(lean_object* v_00_u03b1_356_, lean_object* v_x_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_){
_start:
{
lean_object* v_res_370_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches(v_00_u03b1_356_, v_x_357_, v_a_358_, v_a_359_, v_a_360_, v_a_361_, v_a_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_);
v_res_370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_370_, 0, _res.v0);
}
lean_dec(v_a_368_);
lean_dec_ref(v_a_367_);
lean_dec(v_a_366_);
lean_dec_ref(v_a_365_);
lean_dec(v_a_364_);
lean_dec_ref(v_a_363_);
lean_dec(v_a_362_);
lean_dec_ref(v_a_361_);
lean_dec(v_a_360_);
lean_dec(v_a_359_);
lean_dec_ref(v_a_358_);
return v_res_370_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__0(void){
_start:
{
lean_object* v___x_371_; 
v___x_371_ = l_instMonadEIO___redArg();
return v___x_371_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0(lean_object* v_msg_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_){
_start:
{
lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v_toApplicative_391_; lean_object* v___x_393_; uint8_t v_isShared_394_; uint8_t v_isSharedCheck_459_; 
v___x_389_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__0);
v___x_390_ = l_StateRefT_x27_instMonad___redArg(v___x_389_);
v_toApplicative_391_ = lean_ctor_get(v___x_390_, 0);
v_isSharedCheck_459_ = !lean_is_exclusive(v___x_390_);
if (v_isSharedCheck_459_ == 0)
{
lean_object* v_unused_460_; 
v_unused_460_ = lean_ctor_get(v___x_390_, 1);
lean_dec(v_unused_460_);
v___x_393_ = v___x_390_;
v_isShared_394_ = v_isSharedCheck_459_;
goto v_resetjp_392_;
}
else
{
lean_inc(v_toApplicative_391_);
lean_dec(v___x_390_);
v___x_393_ = lean_box(0);
v_isShared_394_ = v_isSharedCheck_459_;
goto v_resetjp_392_;
}
v_resetjp_392_:
{
lean_object* v_toFunctor_395_; lean_object* v_toSeq_396_; lean_object* v_toSeqLeft_397_; lean_object* v_toSeqRight_398_; lean_object* v___x_400_; uint8_t v_isShared_401_; uint8_t v_isSharedCheck_457_; 
v_toFunctor_395_ = lean_ctor_get(v_toApplicative_391_, 0);
v_toSeq_396_ = lean_ctor_get(v_toApplicative_391_, 2);
v_toSeqLeft_397_ = lean_ctor_get(v_toApplicative_391_, 3);
v_toSeqRight_398_ = lean_ctor_get(v_toApplicative_391_, 4);
v_isSharedCheck_457_ = !lean_is_exclusive(v_toApplicative_391_);
if (v_isSharedCheck_457_ == 0)
{
lean_object* v_unused_458_; 
v_unused_458_ = lean_ctor_get(v_toApplicative_391_, 1);
lean_dec(v_unused_458_);
v___x_400_ = v_toApplicative_391_;
v_isShared_401_ = v_isSharedCheck_457_;
goto v_resetjp_399_;
}
else
{
lean_inc(v_toSeqRight_398_);
lean_inc(v_toSeqLeft_397_);
lean_inc(v_toSeq_396_);
lean_inc(v_toFunctor_395_);
lean_dec(v_toApplicative_391_);
v___x_400_ = lean_box(0);
v_isShared_401_ = v_isSharedCheck_457_;
goto v_resetjp_399_;
}
v_resetjp_399_:
{
lean_object* v___f_402_; lean_object* v___f_403_; lean_object* v___f_404_; lean_object* v___f_405_; lean_object* v___x_406_; lean_object* v___f_407_; lean_object* v___f_408_; lean_object* v___f_409_; lean_object* v___x_411_; 
v___f_402_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__1));
v___f_403_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__2));
lean_inc_ref(v_toFunctor_395_);
v___f_404_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_404_, 0, v_toFunctor_395_);
v___f_405_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_405_, 0, v_toFunctor_395_);
v___x_406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_406_, 0, v___f_404_);
lean_ctor_set(v___x_406_, 1, v___f_405_);
v___f_407_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_407_, 0, v_toSeqRight_398_);
v___f_408_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_408_, 0, v_toSeqLeft_397_);
v___f_409_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_409_, 0, v_toSeq_396_);
if (v_isShared_401_ == 0)
{
lean_ctor_set(v___x_400_, 4, v___f_407_);
lean_ctor_set(v___x_400_, 3, v___f_408_);
lean_ctor_set(v___x_400_, 2, v___f_409_);
lean_ctor_set(v___x_400_, 1, v___f_402_);
lean_ctor_set(v___x_400_, 0, v___x_406_);
v___x_411_ = v___x_400_;
goto v_reusejp_410_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v___x_406_);
lean_ctor_set(v_reuseFailAlloc_456_, 1, v___f_402_);
lean_ctor_set(v_reuseFailAlloc_456_, 2, v___f_409_);
lean_ctor_set(v_reuseFailAlloc_456_, 3, v___f_408_);
lean_ctor_set(v_reuseFailAlloc_456_, 4, v___f_407_);
v___x_411_ = v_reuseFailAlloc_456_;
goto v_reusejp_410_;
}
v_reusejp_410_:
{
lean_object* v___x_413_; 
if (v_isShared_394_ == 0)
{
lean_ctor_set(v___x_393_, 1, v___f_403_);
lean_ctor_set(v___x_393_, 0, v___x_411_);
v___x_413_ = v___x_393_;
goto v_reusejp_412_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v___x_411_);
lean_ctor_set(v_reuseFailAlloc_455_, 1, v___f_403_);
v___x_413_ = v_reuseFailAlloc_455_;
goto v_reusejp_412_;
}
v_reusejp_412_:
{
lean_object* v___x_414_; lean_object* v_toApplicative_415_; lean_object* v___x_417_; uint8_t v_isShared_418_; uint8_t v_isSharedCheck_453_; 
v___x_414_ = l_StateRefT_x27_instMonad___redArg(v___x_413_);
v_toApplicative_415_ = lean_ctor_get(v___x_414_, 0);
v_isSharedCheck_453_ = !lean_is_exclusive(v___x_414_);
if (v_isSharedCheck_453_ == 0)
{
lean_object* v_unused_454_; 
v_unused_454_ = lean_ctor_get(v___x_414_, 1);
lean_dec(v_unused_454_);
v___x_417_ = v___x_414_;
v_isShared_418_ = v_isSharedCheck_453_;
goto v_resetjp_416_;
}
else
{
lean_inc(v_toApplicative_415_);
lean_dec(v___x_414_);
v___x_417_ = lean_box(0);
v_isShared_418_ = v_isSharedCheck_453_;
goto v_resetjp_416_;
}
v_resetjp_416_:
{
lean_object* v_toFunctor_419_; lean_object* v_toSeq_420_; lean_object* v_toSeqLeft_421_; lean_object* v_toSeqRight_422_; lean_object* v___x_424_; uint8_t v_isShared_425_; uint8_t v_isSharedCheck_451_; 
v_toFunctor_419_ = lean_ctor_get(v_toApplicative_415_, 0);
v_toSeq_420_ = lean_ctor_get(v_toApplicative_415_, 2);
v_toSeqLeft_421_ = lean_ctor_get(v_toApplicative_415_, 3);
v_toSeqRight_422_ = lean_ctor_get(v_toApplicative_415_, 4);
v_isSharedCheck_451_ = !lean_is_exclusive(v_toApplicative_415_);
if (v_isSharedCheck_451_ == 0)
{
lean_object* v_unused_452_; 
v_unused_452_ = lean_ctor_get(v_toApplicative_415_, 1);
lean_dec(v_unused_452_);
v___x_424_ = v_toApplicative_415_;
v_isShared_425_ = v_isSharedCheck_451_;
goto v_resetjp_423_;
}
else
{
lean_inc(v_toSeqRight_422_);
lean_inc(v_toSeqLeft_421_);
lean_inc(v_toSeq_420_);
lean_inc(v_toFunctor_419_);
lean_dec(v_toApplicative_415_);
v___x_424_ = lean_box(0);
v_isShared_425_ = v_isSharedCheck_451_;
goto v_resetjp_423_;
}
v_resetjp_423_:
{
lean_object* v___f_426_; lean_object* v___f_427_; lean_object* v___f_428_; lean_object* v___f_429_; lean_object* v___x_430_; lean_object* v___f_431_; lean_object* v___f_432_; lean_object* v___f_433_; lean_object* v___x_435_; 
v___f_426_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__3));
v___f_427_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___closed__4));
lean_inc_ref(v_toFunctor_419_);
v___f_428_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_428_, 0, v_toFunctor_419_);
v___f_429_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_429_, 0, v_toFunctor_419_);
v___x_430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_430_, 0, v___f_428_);
lean_ctor_set(v___x_430_, 1, v___f_429_);
v___f_431_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_431_, 0, v_toSeqRight_422_);
v___f_432_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_432_, 0, v_toSeqLeft_421_);
v___f_433_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_433_, 0, v_toSeq_420_);
if (v_isShared_425_ == 0)
{
lean_ctor_set(v___x_424_, 4, v___f_431_);
lean_ctor_set(v___x_424_, 3, v___f_432_);
lean_ctor_set(v___x_424_, 2, v___f_433_);
lean_ctor_set(v___x_424_, 1, v___f_426_);
lean_ctor_set(v___x_424_, 0, v___x_430_);
v___x_435_ = v___x_424_;
goto v_reusejp_434_;
}
else
{
lean_object* v_reuseFailAlloc_450_; 
v_reuseFailAlloc_450_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_450_, 0, v___x_430_);
lean_ctor_set(v_reuseFailAlloc_450_, 1, v___f_426_);
lean_ctor_set(v_reuseFailAlloc_450_, 2, v___f_433_);
lean_ctor_set(v_reuseFailAlloc_450_, 3, v___f_432_);
lean_ctor_set(v_reuseFailAlloc_450_, 4, v___f_431_);
v___x_435_ = v_reuseFailAlloc_450_;
goto v_reusejp_434_;
}
v_reusejp_434_:
{
lean_object* v___x_437_; 
if (v_isShared_418_ == 0)
{
lean_ctor_set(v___x_417_, 1, v___f_427_);
lean_ctor_set(v___x_417_, 0, v___x_435_);
v___x_437_ = v___x_417_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_449_; 
v_reuseFailAlloc_449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_449_, 0, v___x_435_);
lean_ctor_set(v_reuseFailAlloc_449_, 1, v___f_427_);
v___x_437_ = v_reuseFailAlloc_449_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___f_446_; lean_object* v___x_16488__overap_447_; lean_object* v___x_448_; 
v___x_438_ = l_StateRefT_x27_instMonad___redArg(v___x_437_);
v___x_439_ = l_ReaderT_instMonad___redArg(v___x_438_);
v___x_440_ = l_StateRefT_x27_instMonad___redArg(v___x_439_);
v___x_441_ = l_ReaderT_instMonad___redArg(v___x_440_);
v___x_442_ = l_ReaderT_instMonad___redArg(v___x_441_);
v___x_443_ = l_StateRefT_x27_instMonad___redArg(v___x_442_);
v___x_444_ = lean_box(0);
v___x_445_ = l_instInhabitedOfMonad___redArg(v___x_443_, v___x_444_);
v___f_446_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_446_, 0, v___x_445_);
v___x_16488__overap_447_ = lean_panic_fn_borrowed(v___f_446_, v_msg_376_);
lean_dec_ref(v___f_446_);
lean_inc(v___y_387_);
lean_inc_ref(v___y_386_);
lean_inc(v___y_385_);
lean_inc_ref(v___y_384_);
lean_inc(v___y_383_);
lean_inc_ref(v___y_382_);
lean_inc(v___y_381_);
lean_inc_ref(v___y_380_);
lean_inc(v___y_379_);
lean_inc(v___y_378_);
lean_inc_ref(v___y_377_);
v___x_448_ = lean_apply_12(v___x_16488__overap_447_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_448_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_448_);
lean_dec_ref(v___x_448_);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0___boxed(lean_object* v_msg_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_){
_start:
{
lean_object* v_res_474_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0(v_msg_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_);
v_res_474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_474_, 0, _res.v0);
}
lean_dec(v___y_472_);
lean_dec_ref(v___y_471_);
lean_dec(v___y_470_);
lean_dec_ref(v___y_469_);
lean_dec(v___y_468_);
lean_dec_ref(v___y_467_);
lean_dec(v___y_466_);
lean_dec_ref(v___y_465_);
lean_dec(v___y_464_);
lean_dec(v___y_463_);
lean_dec_ref(v___y_462_);
return v_res_474_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg___lam__0(lean_object* v_k_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v_b_483_, lean_object* v_c_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_){
_start:
{
lean_object* v___x_490_; 
lean_inc(v___y_488_);
lean_inc_ref(v___y_487_);
lean_inc(v___y_486_);
lean_inc_ref(v___y_485_);
lean_inc(v___y_482_);
lean_inc_ref(v___y_481_);
lean_inc(v___y_480_);
lean_inc_ref(v___y_479_);
lean_inc(v___y_478_);
lean_inc(v___y_477_);
lean_inc_ref(v___y_476_);
v___x_490_ = lean_apply_14(v_k_475_, v_b_483_, v_c_484_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_, v___y_485_, v___y_486_, v___y_487_, v___y_488_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_490_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_490_);
lean_dec_ref(v___x_490_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg___lam__0___boxed(lean_object* v_k_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v_b_499_, lean_object* v_c_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_){
_start:
{
lean_object* v_res_506_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg___lam__0(v_k_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_, v_b_499_, v_c_500_, v___y_501_, v___y_502_, v___y_503_, v___y_504_);
v_res_506_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_506_, 0, _res.v0);
}
lean_dec(v___y_504_);
lean_dec_ref(v___y_503_);
lean_dec(v___y_502_);
lean_dec_ref(v___y_501_);
lean_dec(v___y_498_);
lean_dec_ref(v___y_497_);
lean_dec(v___y_496_);
lean_dec_ref(v___y_495_);
lean_dec(v___y_494_);
lean_dec(v___y_493_);
lean_dec_ref(v___y_492_);
return v_res_506_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg(lean_object* v_type_507_, lean_object* v_maxFVars_x3f_508_, lean_object* v_k_509_, uint8_t v_cleanupAnnotations_510_, uint8_t v_whnfType_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_){
_start:
{
lean_object* v___f_524_; lean_object* v___y_525_; uint8_t v___y_526_; 
lean_inc(v___y_518_);
lean_inc_ref(v___y_517_);
lean_inc(v___y_516_);
lean_inc_ref(v___y_515_);
lean_inc(v___y_514_);
lean_inc(v___y_513_);
lean_inc_ref(v___y_512_);
v___f_524_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg___lam__0___boxed), 15, 8);
lean_closure_set(v___f_524_, 0, v_k_509_);
lean_closure_set(v___f_524_, 1, v___y_512_);
lean_closure_set(v___f_524_, 2, v___y_513_);
lean_closure_set(v___f_524_, 3, v___y_514_);
lean_closure_set(v___f_524_, 4, v___y_515_);
lean_closure_set(v___f_524_, 5, v___y_516_);
lean_closure_set(v___f_524_, 6, v___y_517_);
lean_closure_set(v___f_524_, 7, v___y_518_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_507_, v_maxFVars_x3f_508_, v___f_524_, v_cleanupAnnotations_510_, v_whnfType_511_, v___y_519_, v___y_520_, v___y_521_, v___y_522_);
v___y_525_ = _res.v0;
v___y_526_ = _res.v1;
}
if (v___y_526_ == 0)
{
struct lean_results_1 _res = {v___y_525_, v___y_526_};
return _res;
}
else
{
uint8_t v_tag_527_; 
v_tag_527_ = 1;
struct lean_results_1 _res = {v___y_525_, v_tag_527_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg___boxed(lean_object** _args){
lean_object* v_type_528_ = _args[0];
lean_object* v_maxFVars_x3f_529_ = _args[1];
lean_object* v_k_530_ = _args[2];
lean_object* v_cleanupAnnotations_531_ = _args[3];
lean_object* v_whnfType_532_ = _args[4];
lean_object* v___y_533_ = _args[5];
lean_object* v___y_534_ = _args[6];
lean_object* v___y_535_ = _args[7];
lean_object* v___y_536_ = _args[8];
lean_object* v___y_537_ = _args[9];
lean_object* v___y_538_ = _args[10];
lean_object* v___y_539_ = _args[11];
lean_object* v___y_540_ = _args[12];
lean_object* v___y_541_ = _args[13];
lean_object* v___y_542_ = _args[14];
lean_object* v___y_543_ = _args[15];
lean_object* v___y_544_ = _args[16];
_start:
{
uint8_t v_cleanupAnnotations_boxed_545_; uint8_t v_whnfType_boxed_546_; lean_object* v_res_547_; 
v_cleanupAnnotations_boxed_545_ = lean_unbox(v_cleanupAnnotations_531_);
v_whnfType_boxed_546_ = lean_unbox(v_whnfType_532_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg(v_type_528_, v_maxFVars_x3f_529_, v_k_530_, v_cleanupAnnotations_boxed_545_, v_whnfType_boxed_546_, v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_);
v_res_547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_547_, 0, _res.v0);
}
lean_dec(v___y_543_);
lean_dec_ref(v___y_542_);
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
lean_dec(v___y_539_);
lean_dec_ref(v___y_538_);
lean_dec(v___y_537_);
lean_dec_ref(v___y_536_);
lean_dec(v___y_535_);
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
return v_res_547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2(lean_object* v_00_u03b1_548_, lean_object* v_type_549_, lean_object* v_maxFVars_x3f_550_, lean_object* v_k_551_, uint8_t v_cleanupAnnotations_552_, uint8_t v_whnfType_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg(v_type_549_, v_maxFVars_x3f_550_, v_k_551_, v_cleanupAnnotations_552_, v_whnfType_553_, v___y_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_, v___y_563_, v___y_564_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___boxed(lean_object** _args){
lean_object* v_00_u03b1_568_ = _args[0];
lean_object* v_type_569_ = _args[1];
lean_object* v_maxFVars_x3f_570_ = _args[2];
lean_object* v_k_571_ = _args[3];
lean_object* v_cleanupAnnotations_572_ = _args[4];
lean_object* v_whnfType_573_ = _args[5];
lean_object* v___y_574_ = _args[6];
lean_object* v___y_575_ = _args[7];
lean_object* v___y_576_ = _args[8];
lean_object* v___y_577_ = _args[9];
lean_object* v___y_578_ = _args[10];
lean_object* v___y_579_ = _args[11];
lean_object* v___y_580_ = _args[12];
lean_object* v___y_581_ = _args[13];
lean_object* v___y_582_ = _args[14];
lean_object* v___y_583_ = _args[15];
lean_object* v___y_584_ = _args[16];
lean_object* v___y_585_ = _args[17];
_start:
{
uint8_t v_cleanupAnnotations_boxed_586_; uint8_t v_whnfType_boxed_587_; lean_object* v_res_588_; 
v_cleanupAnnotations_boxed_586_ = lean_unbox(v_cleanupAnnotations_572_);
v_whnfType_boxed_587_ = lean_unbox(v_whnfType_573_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2(v_00_u03b1_568_, v_type_569_, v_maxFVars_x3f_570_, v_k_571_, v_cleanupAnnotations_boxed_586_, v_whnfType_boxed_587_, v___y_574_, v___y_575_, v___y_576_, v___y_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_);
v_res_588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_588_, 0, _res.v0);
}
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
lean_dec(v___y_582_);
lean_dec_ref(v___y_581_);
lean_dec(v___y_580_);
lean_dec_ref(v___y_579_);
lean_dec(v___y_578_);
lean_dec_ref(v___y_577_);
lean_dec(v___y_576_);
lean_dec(v___y_575_);
lean_dec_ref(v___y_574_);
return v_res_588_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1_spec__1(lean_object* v_msgData_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_){
_start:
{
lean_object* v___x_595_; lean_object* v_env_596_; uint8_t v___x_597_; lean_object* v_env_598_; lean_object* v___x_599_; lean_object* v_toCold_600_; lean_object* v_mctx_601_; lean_object* v_lctx_602_; lean_object* v_options_603_; lean_object* v___x_604_; lean_object* v___x_605_; uint8_t v_tag_606_; 
v___x_595_ = lean_st_ref_get(v___y_593_);
v_env_596_ = lean_ctor_get(v___x_595_, 0);
lean_inc_ref(v_env_596_);
lean_dec(v___x_595_);
v___x_597_ = 0;
v_env_598_ = l_Lean_Environment_setRecordingDeps(v_env_596_, v___x_597_);
v___x_599_ = lean_st_ref_get(v___y_591_);
v_toCold_600_ = lean_ctor_get(v___y_592_, 0);
v_mctx_601_ = lean_ctor_get(v___x_599_, 0);
lean_inc_ref(v_mctx_601_);
lean_dec(v___x_599_);
v_lctx_602_ = lean_ctor_get(v___y_590_, 2);
v_options_603_ = lean_ctor_get(v_toCold_600_, 2);
lean_inc_ref(v_options_603_);
lean_inc_ref(v_lctx_602_);
v___x_604_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_604_, 0, v_env_598_);
lean_ctor_set(v___x_604_, 1, v_mctx_601_);
lean_ctor_set(v___x_604_, 2, v_lctx_602_);
lean_ctor_set(v___x_604_, 3, v_options_603_);
v___x_605_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_605_, 0, v___x_604_);
lean_ctor_set(v___x_605_, 1, v_msgData_589_);
v_tag_606_ = 0;
struct lean_results_1 _res = {v___x_605_, v_tag_606_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1_spec__1___boxed(lean_object* v_msgData_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_){
_start:
{
lean_object* v_res_613_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1_spec__1(v_msgData_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_);
v_res_613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_613_, 0, _res.v0);
}
lean_dec(v___y_611_);
lean_dec_ref(v___y_610_);
lean_dec(v___y_609_);
lean_dec_ref(v___y_608_);
return v_res_613_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(lean_object* v_cls_617_, lean_object* v_msg_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_){
_start:
{
lean_object* v_ref_624_; lean_object* v___y_625_; uint8_t v___y_626_; lean_object* v___x_627_; lean_object* v_traceState_628_; lean_object* v_env_629_; lean_object* v_nextMacroScope_630_; lean_object* v_ngen_631_; lean_object* v_auxDeclNGen_632_; lean_object* v_cache_633_; lean_object* v_recordedDeps_634_; lean_object* v_messages_635_; lean_object* v_infoState_636_; lean_object* v_snapshotTasks_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_665_; 
v_ref_624_ = lean_ctor_get(v___y_621_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1_spec__1(v_msg_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
v___y_625_ = _res.v0;
v___y_626_ = _res.v1;
}
v___x_627_ = lean_st_ref_take(v___y_622_);
v_traceState_628_ = lean_ctor_get(v___x_627_, 4);
v_env_629_ = lean_ctor_get(v___x_627_, 0);
v_nextMacroScope_630_ = lean_ctor_get(v___x_627_, 1);
v_ngen_631_ = lean_ctor_get(v___x_627_, 2);
v_auxDeclNGen_632_ = lean_ctor_get(v___x_627_, 3);
v_cache_633_ = lean_ctor_get(v___x_627_, 5);
v_recordedDeps_634_ = lean_ctor_get(v___x_627_, 6);
v_messages_635_ = lean_ctor_get(v___x_627_, 7);
v_infoState_636_ = lean_ctor_get(v___x_627_, 8);
v_snapshotTasks_637_ = lean_ctor_get(v___x_627_, 9);
v_isSharedCheck_665_ = !lean_is_exclusive(v___x_627_);
if (v_isSharedCheck_665_ == 0)
{
v___x_639_ = v___x_627_;
v_isShared_640_ = v_isSharedCheck_665_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_snapshotTasks_637_);
lean_inc(v_infoState_636_);
lean_inc(v_messages_635_);
lean_inc(v_recordedDeps_634_);
lean_inc(v_cache_633_);
lean_inc(v_traceState_628_);
lean_inc(v_auxDeclNGen_632_);
lean_inc(v_ngen_631_);
lean_inc(v_nextMacroScope_630_);
lean_inc(v_env_629_);
lean_dec(v___x_627_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_665_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
uint64_t v_tid_641_; lean_object* v_traces_642_; lean_object* v___x_644_; uint8_t v_isShared_645_; uint8_t v_isSharedCheck_664_; 
v_tid_641_ = lean_ctor_get_uint64(v_traceState_628_, sizeof(void*)*1);
v_traces_642_ = lean_ctor_get(v_traceState_628_, 0);
v_isSharedCheck_664_ = !lean_is_exclusive(v_traceState_628_);
if (v_isSharedCheck_664_ == 0)
{
v___x_644_ = v_traceState_628_;
v_isShared_645_ = v_isSharedCheck_664_;
goto v_resetjp_643_;
}
else
{
lean_inc(v_traces_642_);
lean_dec(v_traceState_628_);
v___x_644_ = lean_box(0);
v_isShared_645_ = v_isSharedCheck_664_;
goto v_resetjp_643_;
}
v_resetjp_643_:
{
lean_object* v___x_646_; lean_object* v___x_647_; double v___x_648_; uint8_t v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_657_; 
v___x_646_ = lean_box(0);
v___x_647_ = lean_box(0);
v___x_648_ = lean_float_of_bits(0ULL);
v___x_649_ = 0;
v___x_650_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_651_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_651_, 0, v_cls_617_);
lean_ctor_set(v___x_651_, 1, v___x_647_);
lean_ctor_set(v___x_651_, 2, v___x_650_);
lean_ctor_set_float(v___x_651_, sizeof(void*)*3, v___x_648_);
lean_ctor_set_float(v___x_651_, sizeof(void*)*3 + 8, v___x_648_);
lean_ctor_set_uint8(v___x_651_, sizeof(void*)*3 + 16, v___x_649_);
v___x_652_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_653_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_653_, 0, v___x_651_);
lean_ctor_set(v___x_653_, 1, v___y_625_);
lean_ctor_set(v___x_653_, 2, v___x_652_);
lean_inc(v_ref_624_);
v___x_654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_654_, 0, v_ref_624_);
lean_ctor_set(v___x_654_, 1, v___x_653_);
v___x_655_ = l_Lean_PersistentArray_push___redArg(v_traces_642_, v___x_654_);
if (v_isShared_645_ == 0)
{
lean_ctor_set(v___x_644_, 0, v___x_655_);
v___x_657_ = v___x_644_;
goto v_reusejp_656_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v___x_655_);
lean_ctor_set_uint64(v_reuseFailAlloc_663_, sizeof(void*)*1, v_tid_641_);
v___x_657_ = v_reuseFailAlloc_663_;
goto v_reusejp_656_;
}
v_reusejp_656_:
{
lean_object* v___x_659_; 
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 4, v___x_657_);
v___x_659_ = v___x_639_;
goto v_reusejp_658_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v_env_629_);
lean_ctor_set(v_reuseFailAlloc_662_, 1, v_nextMacroScope_630_);
lean_ctor_set(v_reuseFailAlloc_662_, 2, v_ngen_631_);
lean_ctor_set(v_reuseFailAlloc_662_, 3, v_auxDeclNGen_632_);
lean_ctor_set(v_reuseFailAlloc_662_, 4, v___x_657_);
lean_ctor_set(v_reuseFailAlloc_662_, 5, v_cache_633_);
lean_ctor_set(v_reuseFailAlloc_662_, 6, v_recordedDeps_634_);
lean_ctor_set(v_reuseFailAlloc_662_, 7, v_messages_635_);
lean_ctor_set(v_reuseFailAlloc_662_, 8, v_infoState_636_);
lean_ctor_set(v_reuseFailAlloc_662_, 9, v_snapshotTasks_637_);
v___x_659_ = v_reuseFailAlloc_662_;
goto v_reusejp_658_;
}
v_reusejp_658_:
{
lean_object* v___x_660_; uint8_t v_tag_661_; 
v___x_660_ = lean_st_ref_put(v___y_622_, v___x_659_);
v_tag_661_ = 0;
struct lean_results_1 _res = {v___x_646_, v_tag_661_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___boxed(lean_object* v_cls_666_, lean_object* v_msg_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_){
_start:
{
lean_object* v_res_673_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(v_cls_666_, v_msg_667_, v___y_668_, v___y_669_, v___y_670_, v___y_671_);
v_res_673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_673_, 0, _res.v0);
}
lean_dec(v___y_671_);
lean_dec_ref(v___y_670_);
lean_dec(v___y_669_);
lean_dec_ref(v___y_668_);
return v_res_673_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__3(void){
_start:
{
lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; 
v___x_677_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__2));
v___x_678_ = lean_unsigned_to_nat(6u);
v___x_679_ = lean_unsigned_to_nat(103u);
v___x_680_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__1));
v___x_681_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__0));
v___x_682_ = l_mkPanicMessageWithDecl(v___x_681_, v___x_680_, v___x_679_, v___x_678_, v___x_677_);
return v___x_682_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11(void){
_start:
{
lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_695_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8));
v___x_696_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__10));
v___x_697_ = l_Lean_Name_append(v___x_696_, v___x_695_);
return v___x_697_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__13(void){
_start:
{
lean_object* v___x_699_; lean_object* v___x_700_; 
v___x_699_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__12));
v___x_700_ = l_Lean_stringToMessageData(v___x_699_);
return v___x_700_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__17(void){
_start:
{
lean_object* v___x_706_; lean_object* v___x_707_; 
v___x_706_ = lean_unsigned_to_nat(0u);
v___x_707_ = l_Lean_Level_ofNat(v___x_706_);
return v___x_707_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__18(void){
_start:
{
lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; 
v___x_708_ = lean_box(0);
v___x_709_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__17, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__17_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__17);
v___x_710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_710_, 0, v___x_709_);
lean_ctor_set(v___x_710_, 1, v___x_708_);
return v___x_710_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__19(void){
_start:
{
lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; 
v___x_711_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__18, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__18_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__18);
v___x_712_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__16));
v___x_713_ = l_Lean_mkConst(v___x_712_, v___x_711_);
return v___x_713_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0(lean_object* v___x_714_, lean_object* v_rewrite_715_, lean_object* v_name_716_, lean_object* v_source_717_, lean_object* v_boundSorts_718_, lean_object* v_introductionTemplates_719_, lean_object* v_value_720_, lean_object* v_xs_721_, lean_object* v_body_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_){
_start:
{
lean_object* v___x_735_; uint8_t v___x_736_; 
v___x_735_ = lean_array_get_size(v_xs_721_);
v___x_736_ = lean_nat_dec_eq(v___x_735_, v___x_714_);
if (v___x_736_ == 0)
{
lean_object* v___x_737_; 
lean_dec_ref(v_body_722_);
lean_dec_ref(v_xs_721_);
lean_dec_ref(v_value_720_);
lean_dec_ref(v_introductionTemplates_719_);
lean_dec_ref(v_boundSorts_718_);
lean_dec(v_source_717_);
lean_dec(v_name_716_);
lean_dec_ref(v_rewrite_715_);
v___x_737_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__3, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__3);
return l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0(v___x_737_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_, v___y_729_, v___y_730_, v___y_731_, v___y_732_, v___y_733_);
}
else
{
lean_object* v___y_740_; uint8_t v___y_741_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_body_722_, v___y_728_, v___y_729_, v___y_730_, v___y_731_, v___y_732_, v___y_733_);
v___y_740_ = _res.v0;
v___y_741_ = _res.v1;
}
if (v___y_741_ == 0)
{
lean_object* v___x_742_; 
lean_inc(v___y_733_);
lean_inc_ref(v___y_732_);
lean_inc(v___y_731_);
lean_inc_ref(v___y_730_);
lean_inc(v___y_729_);
lean_inc_ref(v___y_728_);
lean_inc(v___y_727_);
lean_inc_ref(v___y_726_);
lean_inc(v___y_725_);
lean_inc(v___y_724_);
lean_inc_ref(v___y_723_);
v___x_742_ = lean_apply_13(v_rewrite_715_, v___y_740_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_, v___y_729_, v___y_730_, v___y_731_, v___y_732_, v___y_733_, lean_box(0));
if (lean_ptr_tag(v___x_742_) == 0)
{
lean_object* v_a_743_; lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_788_; 
v_a_743_ = lean_ctor_get(v___x_742_, 0);
v_isSharedCheck_788_ = !lean_is_exclusive(v___x_742_);
if (v_isSharedCheck_788_ == 0)
{
v___x_745_ = v___x_742_;
v_isShared_746_ = v_isSharedCheck_788_;
goto v_resetjp_744_;
}
else
{
lean_inc(v_a_743_);
lean_dec(v___x_742_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_788_;
goto v_resetjp_744_;
}
v_resetjp_744_:
{
lean_object* v_type_747_; lean_object* v_type_x27_748_; lean_object* v_proof_x3f_749_; uint8_t v___x_750_; 
v_type_747_ = lean_ctor_get(v_a_743_, 0);
lean_inc_ref(v_type_747_);
v_type_x27_748_ = lean_ctor_get(v_a_743_, 1);
lean_inc_ref(v_type_x27_748_);
v_proof_x3f_749_ = lean_ctor_get(v_a_743_, 2);
lean_inc(v_proof_x3f_749_);
lean_dec(v_a_743_);
v___x_750_ = l_Lean_Expr_isTrue(v_type_x27_748_);
if (v___x_750_ == 0)
{
lean_object* v___y_751_; uint8_t v___y_752_; 
lean_inc_ref(v_type_x27_748_);
lean_inc_ref(v_xs_721_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkForallFVarsS(v_xs_721_, v_type_x27_748_, v___y_728_, v___y_729_, v___y_730_, v___y_731_, v___y_732_, v___y_733_);
v___y_751_ = _res.v0;
v___y_752_ = _res.v1;
}
if (v___y_752_ == 0)
{
lean_object* v___y_754_; lean_object* v___y_763_; lean_object* v___x_781_; 
v___x_781_ = l_Lean_mkAppN(v_value_720_, v_xs_721_);
if (!lean_is_scalar(v_proof_x3f_749_))
{
lean_object* v_val_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
v_val_782_ = lean_ctor_get(v_proof_x3f_749_, 0);
lean_inc(v_val_782_);
lean_dec_ref_known(v_proof_x3f_749_, 1);
v___x_783_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__19, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__19_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__19);
v___x_784_ = l_Lean_mkApp4(v___x_783_, v_type_747_, v_type_x27_748_, v_val_782_, v___x_781_);
v___y_763_ = v___x_784_;
goto v___jp_762_;
}
else
{
lean_dec_ref(v_type_x27_748_);
lean_dec_ref(v_type_747_);
v___y_763_ = v___x_781_;
goto v___jp_762_;
}
v___jp_753_:
{
lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_759_; 
v___x_755_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_755_, 0, v_name_716_);
lean_ctor_set(v___x_755_, 1, v___y_751_);
lean_ctor_set(v___x_755_, 2, v___y_754_);
lean_ctor_set(v___x_755_, 3, v_source_717_);
v___x_756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_756_, 0, v___x_755_);
lean_ctor_set(v___x_756_, 1, v_boundSorts_718_);
v___x_757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_757_, 0, v___x_756_);
lean_ctor_set(v___x_757_, 1, v_introductionTemplates_719_);
if (v_isShared_746_ == 0)
{
lean_ctor_set_tag(v___x_745_, 1);
lean_ctor_set(v___x_745_, 0, v___x_757_);
v___x_759_ = v___x_745_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v___x_757_);
v___x_759_ = v_reuseFailAlloc_761_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
uint8_t v_tag_760_; 
v_tag_760_ = 0;
struct lean_results_1 _res = {v___x_759_, v_tag_760_};
return _res;
}
}
v___jp_762_:
{
uint8_t v___x_764_; lean_object* v___y_765_; uint8_t v___y_766_; 
v___x_764_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_721_, v___y_763_, v___x_750_, v___x_736_, v___x_750_, v___x_736_, v___x_764_, v___y_730_, v___y_731_, v___y_732_, v___y_733_);
v___y_765_ = _res.v0;
v___y_766_ = _res.v1;
}
lean_dec_ref(v_xs_721_);
if (v___y_766_ == 0)
{
lean_object* v_toCold_767_; lean_object* v_options_768_; uint8_t v_hasTrace_769_; 
v_toCold_767_ = lean_ctor_get(v___y_732_, 0);
v_options_768_ = lean_ctor_get(v_toCold_767_, 2);
v_hasTrace_769_ = lean_ctor_get_uint8(v_options_768_, sizeof(void*)*1);
if (v_hasTrace_769_ == 0)
{
v___y_754_ = v___y_765_;
goto v___jp_753_;
}
else
{
lean_object* v_inheritedTraceOptions_770_; lean_object* v___x_771_; lean_object* v___x_772_; uint8_t v___x_773_; 
v_inheritedTraceOptions_770_ = lean_ctor_get(v_toCold_767_, 11);
v___x_771_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8));
v___x_772_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11);
v___x_773_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_770_, v_options_768_, v___x_772_);
if (v___x_773_ == 0)
{
v___y_754_ = v___y_765_;
goto v___jp_753_;
}
else
{
lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___y_777_; uint8_t v___y_778_; 
v___x_774_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__13, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__13_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__13);
lean_inc(v___y_751_);
v___x_775_ = l_Lean_MessageData_ofExpr(v___y_751_);
v___x_776_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_776_, 0, v___x_774_);
lean_ctor_set(v___x_776_, 1, v___x_775_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(v___x_771_, v___x_776_, v___y_730_, v___y_731_, v___y_732_, v___y_733_);
v___y_777_ = _res.v0;
v___y_778_ = _res.v1;
}
if (v___y_778_ == 0)
{
lean_dec(v___y_777_);
v___y_754_ = v___y_765_;
goto v___jp_753_;
}
else
{
uint8_t v_tag_779_; 
lean_dec(v___y_765_);
lean_dec(v___y_751_);
lean_del_object(v___x_745_);
lean_dec_ref(v_introductionTemplates_719_);
lean_dec_ref(v_boundSorts_718_);
lean_dec(v_source_717_);
lean_dec(v_name_716_);
v_tag_779_ = 1;
struct lean_results_1 _res = {v___y_777_, v_tag_779_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_780_; 
lean_dec(v___y_751_);
lean_del_object(v___x_745_);
lean_dec_ref(v_introductionTemplates_719_);
lean_dec_ref(v_boundSorts_718_);
lean_dec(v_source_717_);
lean_dec(v_name_716_);
v_tag_780_ = 1;
struct lean_results_1 _res = {v___y_765_, v_tag_780_};
return _res;
}
}
}
else
{
uint8_t v_tag_785_; 
lean_dec(v_proof_x3f_749_);
lean_dec_ref(v_type_x27_748_);
lean_dec_ref(v_type_747_);
lean_del_object(v___x_745_);
lean_dec_ref(v_xs_721_);
lean_dec_ref(v_value_720_);
lean_dec_ref(v_introductionTemplates_719_);
lean_dec_ref(v_boundSorts_718_);
lean_dec(v_source_717_);
lean_dec(v_name_716_);
v_tag_785_ = 1;
struct lean_results_1 _res = {v___y_751_, v_tag_785_};
return _res;
}
}
else
{
lean_object* v___x_786_; uint8_t v_tag_787_; 
lean_dec(v_proof_x3f_749_);
lean_dec_ref(v_type_x27_748_);
lean_dec_ref(v_type_747_);
lean_del_object(v___x_745_);
lean_dec_ref(v_xs_721_);
lean_dec_ref(v_value_720_);
lean_dec_ref(v_introductionTemplates_719_);
lean_dec_ref(v_boundSorts_718_);
lean_dec(v_source_717_);
lean_dec(v_name_716_);
v___x_786_ = lean_box(0);
v_tag_787_ = 0;
struct lean_results_1 _res = {v___x_786_, v_tag_787_};
return _res;
}
}
}
else
{
lean_object* v_a_789_; uint8_t v_tag_790_; 
lean_dec_ref(v_xs_721_);
lean_dec_ref(v_value_720_);
lean_dec_ref(v_introductionTemplates_719_);
lean_dec_ref(v_boundSorts_718_);
lean_dec(v_source_717_);
lean_dec(v_name_716_);
v_a_789_ = lean_ctor_get(v___x_742_, 0);
lean_inc(v_a_789_);
lean_dec_ref_known(v___x_742_, 1);
v_tag_790_ = 1;
struct lean_results_1 _res = {v_a_789_, v_tag_790_};
return _res;
}
}
else
{
uint8_t v_tag_791_; 
lean_dec_ref(v_xs_721_);
lean_dec_ref(v_value_720_);
lean_dec_ref(v_introductionTemplates_719_);
lean_dec_ref(v_boundSorts_718_);
lean_dec(v_source_717_);
lean_dec(v_name_716_);
lean_dec_ref(v_rewrite_715_);
v_tag_791_ = 1;
struct lean_results_1 _res = {v___y_740_, v_tag_791_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___boxed(lean_object** _args){
lean_object* v___x_792_ = _args[0];
lean_object* v_rewrite_793_ = _args[1];
lean_object* v_name_794_ = _args[2];
lean_object* v_source_795_ = _args[3];
lean_object* v_boundSorts_796_ = _args[4];
lean_object* v_introductionTemplates_797_ = _args[5];
lean_object* v_value_798_ = _args[6];
lean_object* v_xs_799_ = _args[7];
lean_object* v_body_800_ = _args[8];
lean_object* v___y_801_ = _args[9];
lean_object* v___y_802_ = _args[10];
lean_object* v___y_803_ = _args[11];
lean_object* v___y_804_ = _args[12];
lean_object* v___y_805_ = _args[13];
lean_object* v___y_806_ = _args[14];
lean_object* v___y_807_ = _args[15];
lean_object* v___y_808_ = _args[16];
lean_object* v___y_809_ = _args[17];
lean_object* v___y_810_ = _args[18];
lean_object* v___y_811_ = _args[19];
lean_object* v___y_812_ = _args[20];
_start:
{
lean_object* v_res_813_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0(v___x_792_, v_rewrite_793_, v_name_794_, v_source_795_, v_boundSorts_796_, v_introductionTemplates_797_, v_value_798_, v_xs_799_, v_body_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_);
v_res_813_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_813_, 0, _res.v0);
}
lean_dec(v___y_811_);
lean_dec_ref(v___y_810_);
lean_dec(v___y_809_);
lean_dec_ref(v___y_808_);
lean_dec(v___y_807_);
lean_dec_ref(v___y_806_);
lean_dec(v___y_805_);
lean_dec_ref(v___y_804_);
lean_dec(v___y_803_);
lean_dec(v___y_802_);
lean_dec_ref(v___y_801_);
lean_dec(v___x_792_);
return v_res_813_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact(lean_object* v_rewrite_814_, lean_object* v_fact_815_, lean_object* v_a_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_){
_start:
{
lean_object* v_toQuantifiedFact_828_; lean_object* v_hyp_829_; lean_object* v_introductionTemplates_830_; lean_object* v_boundSorts_831_; lean_object* v_name_832_; lean_object* v_type_833_; lean_object* v_value_834_; lean_object* v_source_835_; lean_object* v_n_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___f_839_; lean_object* v___x_840_; uint8_t v___x_841_; 
v_toQuantifiedFact_828_ = lean_ctor_get(v_fact_815_, 0);
lean_inc_ref(v_toQuantifiedFact_828_);
v_hyp_829_ = lean_ctor_get(v_toQuantifiedFact_828_, 0);
lean_inc_ref(v_hyp_829_);
v_introductionTemplates_830_ = lean_ctor_get(v_fact_815_, 1);
lean_inc_ref(v_introductionTemplates_830_);
lean_dec_ref(v_fact_815_);
v_boundSorts_831_ = lean_ctor_get(v_toQuantifiedFact_828_, 1);
lean_inc_ref(v_boundSorts_831_);
lean_dec_ref(v_toQuantifiedFact_828_);
v_name_832_ = lean_ctor_get(v_hyp_829_, 0);
lean_inc(v_name_832_);
v_type_833_ = lean_ctor_get(v_hyp_829_, 1);
lean_inc_ref(v_type_833_);
v_value_834_ = lean_ctor_get(v_hyp_829_, 2);
lean_inc_ref(v_value_834_);
v_source_835_ = lean_ctor_get(v_hyp_829_, 3);
lean_inc(v_source_835_);
lean_dec_ref(v_hyp_829_);
v_n_836_ = lean_array_get_size(v_boundSorts_831_);
v___x_837_ = lean_unsigned_to_nat(2u);
v___x_838_ = lean_nat_mul(v___x_837_, v_n_836_);
lean_inc(v___x_838_);
v___f_839_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___boxed), 21, 7);
lean_closure_set(v___f_839_, 0, v___x_838_);
lean_closure_set(v___f_839_, 1, v_rewrite_814_);
lean_closure_set(v___f_839_, 2, v_name_832_);
lean_closure_set(v___f_839_, 3, v_source_835_);
lean_closure_set(v___f_839_, 4, v_boundSorts_831_);
lean_closure_set(v___f_839_, 5, v_introductionTemplates_830_);
lean_closure_set(v___f_839_, 6, v_value_834_);
v___x_840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_840_, 0, v___x_838_);
v___x_841_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg(v_type_833_, v___x_840_, v___f_839_, v___x_841_, v___x_841_, v_a_816_, v_a_817_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___boxed(lean_object* v_rewrite_844_, lean_object* v_fact_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_, lean_object* v_a_855_, lean_object* v_a_856_, lean_object* v_a_857_){
_start:
{
lean_object* v_res_858_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact(v_rewrite_844_, v_fact_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_, v_a_854_, v_a_855_, v_a_856_);
v_res_858_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_858_, 0, _res.v0);
}
lean_dec(v_a_856_);
lean_dec_ref(v_a_855_);
lean_dec(v_a_854_);
lean_dec_ref(v_a_853_);
lean_dec(v_a_852_);
lean_dec_ref(v_a_851_);
lean_dec(v_a_850_);
lean_dec_ref(v_a_849_);
lean_dec(v_a_848_);
lean_dec(v_a_847_);
lean_dec_ref(v_a_846_);
return v_res_858_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1(lean_object* v_cls_859_, lean_object* v_msg_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(v_cls_859_, v_msg_860_, v___y_868_, v___y_869_, v___y_870_, v___y_871_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___boxed(lean_object* v_cls_875_, lean_object* v_msg_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_){
_start:
{
lean_object* v_res_889_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1(v_cls_875_, v_msg_876_, v___y_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_, v___y_887_);
v_res_889_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_889_, 0, _res.v0);
}
lean_dec(v___y_887_);
lean_dec_ref(v___y_886_);
lean_dec(v___y_885_);
lean_dec_ref(v___y_884_);
lean_dec(v___y_883_);
lean_dec_ref(v___y_882_);
lean_dec(v___y_881_);
lean_dec_ref(v___y_880_);
lean_dec(v___y_879_);
lean_dec(v___y_878_);
lean_dec_ref(v___y_877_);
return v_res_889_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; 
v___x_890_ = lean_unsigned_to_nat(32u);
v___x_891_ = lean_mk_empty_array_with_capacity(v___x_890_);
v___x_892_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_892_, 0, v___x_891_);
return v___x_892_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; 
v___x_893_ = ((size_t)5ULL);
v___x_894_ = lean_unsigned_to_nat(0u);
v___x_895_ = lean_unsigned_to_nat(32u);
v___x_896_ = lean_mk_empty_array_with_capacity(v___x_895_);
v___x_897_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0);
v___x_898_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_898_, 0, v___x_897_);
lean_ctor_set(v___x_898_, 1, v___x_896_);
lean_ctor_set(v___x_898_, 2, v___x_894_);
lean_ctor_set(v___x_898_, 3, v___x_894_);
lean_ctor_set_usize(v___x_898_, 4, v___x_893_);
return v___x_898_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(lean_object* v___y_899_){
_start:
{
lean_object* v___x_901_; lean_object* v_traceState_902_; lean_object* v_traces_903_; lean_object* v___x_904_; lean_object* v_traceState_905_; lean_object* v_env_906_; lean_object* v_nextMacroScope_907_; lean_object* v_ngen_908_; lean_object* v_auxDeclNGen_909_; lean_object* v_cache_910_; lean_object* v_recordedDeps_911_; lean_object* v_messages_912_; lean_object* v_infoState_913_; lean_object* v_snapshotTasks_914_; lean_object* v___x_916_; uint8_t v_isShared_917_; uint8_t v_isSharedCheck_933_; 
v___x_901_ = lean_st_ref_get(v___y_899_);
v_traceState_902_ = lean_ctor_get(v___x_901_, 4);
lean_inc_ref(v_traceState_902_);
lean_dec(v___x_901_);
v_traces_903_ = lean_ctor_get(v_traceState_902_, 0);
lean_inc_ref(v_traces_903_);
lean_dec_ref(v_traceState_902_);
v___x_904_ = lean_st_ref_take(v___y_899_);
v_traceState_905_ = lean_ctor_get(v___x_904_, 4);
v_env_906_ = lean_ctor_get(v___x_904_, 0);
v_nextMacroScope_907_ = lean_ctor_get(v___x_904_, 1);
v_ngen_908_ = lean_ctor_get(v___x_904_, 2);
v_auxDeclNGen_909_ = lean_ctor_get(v___x_904_, 3);
v_cache_910_ = lean_ctor_get(v___x_904_, 5);
v_recordedDeps_911_ = lean_ctor_get(v___x_904_, 6);
v_messages_912_ = lean_ctor_get(v___x_904_, 7);
v_infoState_913_ = lean_ctor_get(v___x_904_, 8);
v_snapshotTasks_914_ = lean_ctor_get(v___x_904_, 9);
v_isSharedCheck_933_ = !lean_is_exclusive(v___x_904_);
if (v_isSharedCheck_933_ == 0)
{
v___x_916_ = v___x_904_;
v_isShared_917_ = v_isSharedCheck_933_;
goto v_resetjp_915_;
}
else
{
lean_inc(v_snapshotTasks_914_);
lean_inc(v_infoState_913_);
lean_inc(v_messages_912_);
lean_inc(v_recordedDeps_911_);
lean_inc(v_cache_910_);
lean_inc(v_traceState_905_);
lean_inc(v_auxDeclNGen_909_);
lean_inc(v_ngen_908_);
lean_inc(v_nextMacroScope_907_);
lean_inc(v_env_906_);
lean_dec(v___x_904_);
v___x_916_ = lean_box(0);
v_isShared_917_ = v_isSharedCheck_933_;
goto v_resetjp_915_;
}
v_resetjp_915_:
{
uint64_t v_tid_918_; lean_object* v___x_920_; uint8_t v_isShared_921_; uint8_t v_isSharedCheck_931_; 
v_tid_918_ = lean_ctor_get_uint64(v_traceState_905_, sizeof(void*)*1);
v_isSharedCheck_931_ = !lean_is_exclusive(v_traceState_905_);
if (v_isSharedCheck_931_ == 0)
{
lean_object* v_unused_932_; 
v_unused_932_ = lean_ctor_get(v_traceState_905_, 0);
lean_dec(v_unused_932_);
v___x_920_ = v_traceState_905_;
v_isShared_921_ = v_isSharedCheck_931_;
goto v_resetjp_919_;
}
else
{
lean_dec(v_traceState_905_);
v___x_920_ = lean_box(0);
v_isShared_921_ = v_isSharedCheck_931_;
goto v_resetjp_919_;
}
v_resetjp_919_:
{
lean_object* v___x_922_; lean_object* v___x_924_; 
v___x_922_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1);
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 0, v___x_922_);
v___x_924_ = v___x_920_;
goto v_reusejp_923_;
}
else
{
lean_object* v_reuseFailAlloc_930_; 
v_reuseFailAlloc_930_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_930_, 0, v___x_922_);
lean_ctor_set_uint64(v_reuseFailAlloc_930_, sizeof(void*)*1, v_tid_918_);
v___x_924_ = v_reuseFailAlloc_930_;
goto v_reusejp_923_;
}
v_reusejp_923_:
{
lean_object* v___x_926_; 
if (v_isShared_917_ == 0)
{
lean_ctor_set(v___x_916_, 4, v___x_924_);
v___x_926_ = v___x_916_;
goto v_reusejp_925_;
}
else
{
lean_object* v_reuseFailAlloc_929_; 
v_reuseFailAlloc_929_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_929_, 0, v_env_906_);
lean_ctor_set(v_reuseFailAlloc_929_, 1, v_nextMacroScope_907_);
lean_ctor_set(v_reuseFailAlloc_929_, 2, v_ngen_908_);
lean_ctor_set(v_reuseFailAlloc_929_, 3, v_auxDeclNGen_909_);
lean_ctor_set(v_reuseFailAlloc_929_, 4, v___x_924_);
lean_ctor_set(v_reuseFailAlloc_929_, 5, v_cache_910_);
lean_ctor_set(v_reuseFailAlloc_929_, 6, v_recordedDeps_911_);
lean_ctor_set(v_reuseFailAlloc_929_, 7, v_messages_912_);
lean_ctor_set(v_reuseFailAlloc_929_, 8, v_infoState_913_);
lean_ctor_set(v_reuseFailAlloc_929_, 9, v_snapshotTasks_914_);
v___x_926_ = v_reuseFailAlloc_929_;
goto v_reusejp_925_;
}
v_reusejp_925_:
{
lean_object* v___x_927_; uint8_t v_tag_928_; 
v___x_927_ = lean_st_ref_put(v___y_899_, v___x_926_);
v_tag_928_ = 0;
struct lean_results_1 _res = {v_traces_903_, v_tag_928_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___boxed(lean_object* v___y_934_, lean_object* v___y_935_){
_start:
{
lean_object* v_res_936_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_934_);
v_res_936_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_936_, 0, _res.v0);
}
lean_dec(v___y_934_);
return v_res_936_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1(lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_947_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___boxed(lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_){
_start:
{
lean_object* v_res_963_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1(v___y_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_, v___y_956_, v___y_957_, v___y_958_, v___y_959_, v___y_960_, v___y_961_);
v_res_963_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_963_, 0, _res.v0);
}
lean_dec(v___y_961_);
lean_dec_ref(v___y_960_);
lean_dec(v___y_959_);
lean_dec_ref(v___y_958_);
lean_dec(v___y_957_);
lean_dec_ref(v___y_956_);
lean_dec(v___y_955_);
lean_dec_ref(v___y_954_);
lean_dec(v___y_953_);
lean_dec(v___y_952_);
lean_dec_ref(v___y_951_);
return v_res_963_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(lean_object* v_opts_964_, lean_object* v_opt_965_){
_start:
{
lean_object* v_name_966_; lean_object* v_defValue_967_; lean_object* v_map_968_; lean_object* v___x_969_; 
v_name_966_ = lean_ctor_get(v_opt_965_, 0);
v_defValue_967_ = lean_ctor_get(v_opt_965_, 1);
v_map_968_ = lean_ctor_get(v_opts_964_, 0);
v___x_969_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_968_, v_name_966_);
if (!lean_is_scalar(v___x_969_))
{
lean_object* v_val_971_; 
v_val_971_ = lean_ctor_get(v___x_969_, 0);
lean_inc(v_val_971_);
lean_dec_ref_known(v___x_969_, 1);
if (lean_obj_tag(v_val_971_) == 1)
{
uint8_t v_v_972_; 
v_v_972_ = lean_ctor_get_uint8(v_val_971_, 0);
lean_dec_ref_known(v_val_971_, 0);
return v_v_972_;
}
else
{
uint8_t v___x_973_; 
lean_dec(v_val_971_);
v___x_973_ = lean_unbox(v_defValue_967_);
return v___x_973_;
}
}
else
{
uint8_t v___x_970_; 
v___x_970_ = lean_unbox(v_defValue_967_);
return v___x_970_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2___boxed(lean_object* v_opts_974_, lean_object* v_opt_975_){
_start:
{
uint8_t v_res_976_; lean_object* v_r_977_; 
v_res_976_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_974_, v_opt_975_);
lean_dec_ref(v_opt_975_);
lean_dec_ref(v_opts_974_);
v_r_977_ = lean_box(v_res_976_);
return v_r_977_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1(void){
_start:
{
lean_object* v___x_979_; lean_object* v___x_980_; 
v___x_979_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__0));
v___x_980_ = l_Lean_stringToMessageData(v___x_979_);
return v___x_980_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0(lean_object* v_x_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_){
_start:
{
lean_object* v___x_994_; uint8_t v_tag_995_; 
v___x_994_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1);
v_tag_995_ = 0;
struct lean_results_1 _res = {v___x_994_, v_tag_995_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___boxed(lean_object* v_x_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_){
_start:
{
lean_object* v_res_1009_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0(v_x_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1007_);
v_res_1009_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1009_, 0, _res.v0);
}
lean_dec(v___y_1007_);
lean_dec_ref(v___y_1006_);
lean_dec(v___y_1005_);
lean_dec_ref(v___y_1004_);
lean_dec(v___y_1003_);
lean_dec_ref(v___y_1002_);
lean_dec(v___y_1001_);
lean_dec_ref(v___y_1000_);
lean_dec(v___y_999_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec_ref(v_x_996_);
return v_res_1009_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0(lean_object* v_dsimpMethods_1010_, lean_object* v_dsimpConfig_1011_, lean_object* v_simpMethods_1012_, lean_object* v_simpConfig_1013_, lean_object* v_type_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_){
_start:
{
uint8_t v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___y_1031_; uint8_t v___y_1032_; 
v___x_1027_ = 0;
v___x_1028_ = lean_box(0);
v___x_1029_ = lean_box(6);
lean_inc_ref(v_type_1014_);
v___x_1030_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1030_, 0, v___x_1028_);
lean_ctor_set(v___x_1030_, 1, v_type_1014_);
lean_ctor_set(v___x_1030_, 2, v_type_1014_);
lean_ctor_set(v___x_1030_, 3, v___x_1029_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(v___x_1027_, v_dsimpMethods_1010_, v_dsimpConfig_1011_, v___x_1030_, v___y_1016_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
v___y_1031_ = _res.v0;
v___y_1032_ = _res.v1;
}
if (v___y_1032_ == 0)
{
lean_object* v_type_1033_; uint8_t v___x_1034_; lean_object* v___y_1035_; uint8_t v___y_1036_; 
v_type_1033_ = lean_ctor_get(v___y_1031_, 1);
lean_inc_ref_n(v_type_1033_, 2);
lean_dec(v___y_1031_);
v___x_1034_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg(v___x_1034_, v_simpMethods_1012_, v_simpConfig_1013_, v_type_1033_, v___y_1016_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
v___y_1035_ = _res.v0;
v___y_1036_ = _res.v1;
}
if (v___y_1036_ == 0)
{
if (lean_obj_tag(v___y_1035_) == 0)
{
lean_object* v___x_1037_; lean_object* v___x_1038_; uint8_t v_tag_1039_; 
lean_dec_ref_known(v___y_1035_, 0);
v___x_1037_ = lean_box(0);
lean_inc_ref(v_type_1033_);
v___x_1038_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1038_, 0, v_type_1033_);
lean_ctor_set(v___x_1038_, 1, v_type_1033_);
lean_ctor_set(v___x_1038_, 2, v___x_1037_);
v_tag_1039_ = 0;
struct lean_results_1 _res = {v___x_1038_, v_tag_1039_};
return _res;
}
else
{
lean_object* v_e_x27_1040_; lean_object* v_proof_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; uint8_t v_tag_1044_; 
v_e_x27_1040_ = lean_ctor_get(v___y_1035_, 0);
lean_inc_ref(v_e_x27_1040_);
v_proof_1041_ = lean_ctor_get(v___y_1035_, 1);
lean_inc_ref(v_proof_1041_);
lean_dec_ref_known(v___y_1035_, 2);
v___x_1042_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1042_, 0, v_proof_1041_);
v___x_1043_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1043_, 0, v_type_1033_);
lean_ctor_set(v___x_1043_, 1, v_e_x27_1040_);
lean_ctor_set(v___x_1043_, 2, v___x_1042_);
v_tag_1044_ = 0;
struct lean_results_1 _res = {v___x_1043_, v_tag_1044_};
return _res;
}
}
else
{
uint8_t v_tag_1045_; 
lean_dec_ref(v_type_1033_);
v_tag_1045_ = 1;
struct lean_results_1 _res = {v___y_1035_, v_tag_1045_};
return _res;
}
}
else
{
uint8_t v_tag_1046_; 
lean_dec_ref(v_simpConfig_1013_);
lean_dec_ref(v_simpMethods_1012_);
v_tag_1046_ = 1;
struct lean_results_1 _res = {v___y_1031_, v_tag_1046_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0___boxed(lean_object** _args){
lean_object* v_dsimpMethods_1047_ = _args[0];
lean_object* v_dsimpConfig_1048_ = _args[1];
lean_object* v_simpMethods_1049_ = _args[2];
lean_object* v_simpConfig_1050_ = _args[3];
lean_object* v_type_1051_ = _args[4];
lean_object* v___y_1052_ = _args[5];
lean_object* v___y_1053_ = _args[6];
lean_object* v___y_1054_ = _args[7];
lean_object* v___y_1055_ = _args[8];
lean_object* v___y_1056_ = _args[9];
lean_object* v___y_1057_ = _args[10];
lean_object* v___y_1058_ = _args[11];
lean_object* v___y_1059_ = _args[12];
lean_object* v___y_1060_ = _args[13];
lean_object* v___y_1061_ = _args[14];
lean_object* v___y_1062_ = _args[15];
lean_object* v___y_1063_ = _args[16];
_start:
{
lean_object* v_res_1064_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0(v_dsimpMethods_1047_, v_dsimpConfig_1048_, v_simpMethods_1049_, v_simpConfig_1050_, v_type_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_);
v_res_1064_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1064_, 0, _res.v0);
}
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
lean_dec(v___y_1060_);
lean_dec_ref(v___y_1059_);
lean_dec(v___y_1058_);
lean_dec_ref(v___y_1057_);
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
lean_dec(v___y_1054_);
lean_dec(v___y_1053_);
lean_dec_ref(v___y_1052_);
return v_res_1064_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(lean_object* v_dsimpMethods_1065_, lean_object* v_dsimpConfig_1066_, lean_object* v_simpMethods_1067_, lean_object* v_simpConfig_1068_, lean_object* v_as_1069_, size_t v_i_1070_, size_t v_stop_1071_, lean_object* v_b_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_){
_start:
{
lean_object* v_a_1086_; uint8_t v___x_1091_; 
v___x_1091_ = lean_usize_dec_eq(v_i_1070_, v_stop_1071_);
if (v___x_1091_ == 0)
{
lean_object* v___f_1092_; lean_object* v___x_1093_; lean_object* v___y_1094_; uint8_t v___y_1095_; 
lean_inc_ref(v_simpConfig_1068_);
lean_inc_ref(v_simpMethods_1067_);
lean_inc_ref(v_dsimpConfig_1066_);
lean_inc_ref(v_dsimpMethods_1065_);
v___f_1092_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0___boxed), 17, 4);
lean_closure_set(v___f_1092_, 0, v_dsimpMethods_1065_);
lean_closure_set(v___f_1092_, 1, v_dsimpConfig_1066_);
lean_closure_set(v___f_1092_, 2, v_simpMethods_1067_);
lean_closure_set(v___f_1092_, 3, v_simpConfig_1068_);
v___x_1093_ = lean_array_uget_borrowed(v_as_1069_, v_i_1070_);
lean_inc(v___x_1093_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact(v___f_1092_, v___x_1093_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_);
v___y_1094_ = _res.v0;
v___y_1095_ = _res.v1;
}
if (v___y_1095_ == 0)
{
if (!lean_is_scalar(v___y_1094_))
{
lean_object* v_val_1096_; lean_object* v___x_1097_; 
v_val_1096_ = lean_ctor_get(v___y_1094_, 0);
lean_inc(v_val_1096_);
lean_dec_ref_known(v___y_1094_, 1);
v___x_1097_ = lean_array_push(v_b_1072_, v_val_1096_);
v_a_1086_ = v___x_1097_;
goto v___jp_1085_;
}
else
{
v_a_1086_ = v_b_1072_;
goto v___jp_1085_;
}
}
else
{
uint8_t v_tag_1098_; 
lean_dec_ref(v_b_1072_);
lean_dec_ref(v_simpConfig_1068_);
lean_dec_ref(v_simpMethods_1067_);
lean_dec_ref(v_dsimpConfig_1066_);
lean_dec_ref(v_dsimpMethods_1065_);
v_tag_1098_ = 1;
struct lean_results_1 _res = {v___y_1094_, v_tag_1098_};
return _res;
}
}
else
{
uint8_t v_tag_1099_; 
lean_dec_ref(v_simpConfig_1068_);
lean_dec_ref(v_simpMethods_1067_);
lean_dec_ref(v_dsimpConfig_1066_);
lean_dec_ref(v_dsimpMethods_1065_);
v_tag_1099_ = 0;
struct lean_results_1 _res = {v_b_1072_, v_tag_1099_};
return _res;
}
v___jp_1085_:
{
size_t v___x_1087_; size_t v___x_1088_; 
v___x_1087_ = ((size_t)1ULL);
v___x_1088_ = lean_usize_add(v_i_1070_, v___x_1087_);
v_i_1070_ = v___x_1088_;
v_b_1072_ = v_a_1086_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___boxed(lean_object** _args){
lean_object* v_dsimpMethods_1100_ = _args[0];
lean_object* v_dsimpConfig_1101_ = _args[1];
lean_object* v_simpMethods_1102_ = _args[2];
lean_object* v_simpConfig_1103_ = _args[3];
lean_object* v_as_1104_ = _args[4];
lean_object* v_i_1105_ = _args[5];
lean_object* v_stop_1106_ = _args[6];
lean_object* v_b_1107_ = _args[7];
lean_object* v___y_1108_ = _args[8];
lean_object* v___y_1109_ = _args[9];
lean_object* v___y_1110_ = _args[10];
lean_object* v___y_1111_ = _args[11];
lean_object* v___y_1112_ = _args[12];
lean_object* v___y_1113_ = _args[13];
lean_object* v___y_1114_ = _args[14];
lean_object* v___y_1115_ = _args[15];
lean_object* v___y_1116_ = _args[16];
lean_object* v___y_1117_ = _args[17];
lean_object* v___y_1118_ = _args[18];
lean_object* v___y_1119_ = _args[19];
_start:
{
size_t v_i_boxed_1120_; size_t v_stop_boxed_1121_; lean_object* v_res_1122_; 
v_i_boxed_1120_ = lean_unbox_usize(v_i_1105_);
lean_dec(v_i_1105_);
v_stop_boxed_1121_ = lean_unbox_usize(v_stop_1106_);
lean_dec(v_stop_1106_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(v_dsimpMethods_1100_, v_dsimpConfig_1101_, v_simpMethods_1102_, v_simpConfig_1103_, v_as_1104_, v_i_boxed_1120_, v_stop_boxed_1121_, v_b_1107_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_);
v_res_1122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1122_, 0, _res.v0);
}
lean_dec(v___y_1118_);
lean_dec_ref(v___y_1117_);
lean_dec(v___y_1116_);
lean_dec_ref(v___y_1115_);
lean_dec(v___y_1114_);
lean_dec_ref(v___y_1113_);
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
lean_dec(v___y_1110_);
lean_dec(v___y_1109_);
lean_dec_ref(v___y_1108_);
lean_dec_ref(v_as_1104_);
return v_res_1122_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0(lean_object* v_dsimpMethods_1125_, lean_object* v_dsimpConfig_1126_, lean_object* v_simpMethods_1127_, lean_object* v_simpConfig_1128_, lean_object* v_as_1129_, lean_object* v_start_1130_, lean_object* v_stop_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_){
_start:
{
lean_object* v___x_1144_; uint8_t v___x_1145_; 
v___x_1144_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0___closed__0));
v___x_1145_ = lean_nat_dec_lt(v_start_1130_, v_stop_1131_);
if (v___x_1145_ == 0)
{
uint8_t v_tag_1146_; 
lean_dec_ref(v_simpConfig_1128_);
lean_dec_ref(v_simpMethods_1127_);
lean_dec_ref(v_dsimpConfig_1126_);
lean_dec_ref(v_dsimpMethods_1125_);
v_tag_1146_ = 0;
struct lean_results_1 _res = {v___x_1144_, v_tag_1146_};
return _res;
}
else
{
lean_object* v___x_1147_; uint8_t v___x_1148_; 
v___x_1147_ = lean_array_get_size(v_as_1129_);
v___x_1148_ = lean_nat_dec_le(v_stop_1131_, v___x_1147_);
if (v___x_1148_ == 0)
{
uint8_t v___x_1149_; 
v___x_1149_ = lean_nat_dec_lt(v_start_1130_, v___x_1147_);
if (v___x_1149_ == 0)
{
uint8_t v_tag_1150_; 
lean_dec_ref(v_simpConfig_1128_);
lean_dec_ref(v_simpMethods_1127_);
lean_dec_ref(v_dsimpConfig_1126_);
lean_dec_ref(v_dsimpMethods_1125_);
v_tag_1150_ = 0;
struct lean_results_1 _res = {v___x_1144_, v_tag_1150_};
return _res;
}
else
{
size_t v___x_1151_; size_t v___x_1152_; 
v___x_1151_ = lean_usize_of_nat(v_start_1130_);
v___x_1152_ = lean_usize_of_nat(v___x_1147_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(v_dsimpMethods_1125_, v_dsimpConfig_1126_, v_simpMethods_1127_, v_simpConfig_1128_, v_as_1129_, v___x_1151_, v___x_1152_, v___x_1144_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_);
}
}
else
{
size_t v___x_1155_; size_t v___x_1156_; 
v___x_1155_ = lean_usize_of_nat(v_start_1130_);
v___x_1156_ = lean_usize_of_nat(v_stop_1131_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(v_dsimpMethods_1125_, v_dsimpConfig_1126_, v_simpMethods_1127_, v_simpConfig_1128_, v_as_1129_, v___x_1155_, v___x_1156_, v___x_1144_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_);
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0___boxed(lean_object** _args){
lean_object* v_dsimpMethods_1159_ = _args[0];
lean_object* v_dsimpConfig_1160_ = _args[1];
lean_object* v_simpMethods_1161_ = _args[2];
lean_object* v_simpConfig_1162_ = _args[3];
lean_object* v_as_1163_ = _args[4];
lean_object* v_start_1164_ = _args[5];
lean_object* v_stop_1165_ = _args[6];
lean_object* v___y_1166_ = _args[7];
lean_object* v___y_1167_ = _args[8];
lean_object* v___y_1168_ = _args[9];
lean_object* v___y_1169_ = _args[10];
lean_object* v___y_1170_ = _args[11];
lean_object* v___y_1171_ = _args[12];
lean_object* v___y_1172_ = _args[13];
lean_object* v___y_1173_ = _args[14];
lean_object* v___y_1174_ = _args[15];
lean_object* v___y_1175_ = _args[16];
lean_object* v___y_1176_ = _args[17];
lean_object* v___y_1177_ = _args[18];
_start:
{
lean_object* v_res_1178_; 
{
struct lean_results_1 _res = l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0(v_dsimpMethods_1159_, v_dsimpConfig_1160_, v_simpMethods_1161_, v_simpConfig_1162_, v_as_1163_, v_start_1164_, v_stop_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_, v___y_1176_);
v_res_1178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1178_, 0, _res.v0);
}
lean_dec(v___y_1176_);
lean_dec_ref(v___y_1175_);
lean_dec(v___y_1174_);
lean_dec_ref(v___y_1173_);
lean_dec(v___y_1172_);
lean_dec_ref(v___y_1171_);
lean_dec(v___y_1170_);
lean_dec_ref(v___y_1169_);
lean_dec(v___y_1168_);
lean_dec(v___y_1167_);
lean_dec_ref(v___y_1166_);
lean_dec(v_stop_1165_);
lean_dec(v_start_1164_);
lean_dec_ref(v_as_1163_);
return v_res_1178_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1(lean_object* v_quantifiedFacts_1179_, lean_object* v_dsimpMethods_1180_, lean_object* v_dsimpConfig_1181_, lean_object* v_simpMethods_1182_, lean_object* v_simpConfig_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_){
_start:
{
lean_object* v___x_1196_; lean_object* v___x_1197_; 
v___x_1196_ = lean_unsigned_to_nat(0u);
v___x_1197_ = lean_array_get_size(v_quantifiedFacts_1179_);
return l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0(v_dsimpMethods_1180_, v_dsimpConfig_1181_, v_simpMethods_1182_, v_simpConfig_1183_, v_quantifiedFacts_1179_, v___x_1196_, v___x_1197_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_, v___y_1194_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1___boxed(lean_object** _args){
lean_object* v_quantifiedFacts_1200_ = _args[0];
lean_object* v_dsimpMethods_1201_ = _args[1];
lean_object* v_dsimpConfig_1202_ = _args[2];
lean_object* v_simpMethods_1203_ = _args[3];
lean_object* v_simpConfig_1204_ = _args[4];
lean_object* v___y_1205_ = _args[5];
lean_object* v___y_1206_ = _args[6];
lean_object* v___y_1207_ = _args[7];
lean_object* v___y_1208_ = _args[8];
lean_object* v___y_1209_ = _args[9];
lean_object* v___y_1210_ = _args[10];
lean_object* v___y_1211_ = _args[11];
lean_object* v___y_1212_ = _args[12];
lean_object* v___y_1213_ = _args[13];
lean_object* v___y_1214_ = _args[14];
lean_object* v___y_1215_ = _args[15];
lean_object* v___y_1216_ = _args[16];
_start:
{
lean_object* v_res_1217_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1(v_quantifiedFacts_1200_, v_dsimpMethods_1201_, v_dsimpConfig_1202_, v_simpMethods_1203_, v_simpConfig_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_);
v_res_1217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1217_, 0, _res.v0);
}
lean_dec(v___y_1215_);
lean_dec_ref(v___y_1214_);
lean_dec(v___y_1213_);
lean_dec_ref(v___y_1212_);
lean_dec(v___y_1211_);
lean_dec_ref(v___y_1210_);
lean_dec(v___y_1209_);
lean_dec_ref(v___y_1208_);
lean_dec(v___y_1207_);
lean_dec(v___y_1206_);
lean_dec_ref(v___y_1205_);
lean_dec_ref(v_quantifiedFacts_1200_);
return v_res_1217_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(lean_object* v_x_1218_){
_start:
{
if (lean_ptr_tag(v_x_1218_) == 0)
{
lean_object* v_a_1220_; uint8_t v_tag_1221_; 
v_a_1220_ = lean_ctor_get(v_x_1218_, 0);
v_tag_1221_ = 1;
lean_inc(v_a_1220_);
struct lean_results_1 _res = {v_a_1220_, v_tag_1221_};
return _res;
}
else
{
lean_object* v_a_1222_; uint8_t v_tag_1223_; 
v_a_1222_ = lean_ctor_get(v_x_1218_, 0);
v_tag_1223_ = 0;
lean_inc(v_a_1222_);
struct lean_results_1 _res = {v_a_1222_, v_tag_1223_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg___boxed(lean_object* v_x_1224_, lean_object* v___y_1225_){
_start:
{
lean_object* v_res_1226_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_x_1224_);
v_res_1226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1226_, 0, _res.v0);
}
lean_dec_ref(v_x_1224_);
return v_res_1226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(lean_object* v_opts_1227_, lean_object* v_opt_1228_){
_start:
{
lean_object* v_name_1229_; lean_object* v_defValue_1230_; lean_object* v_map_1231_; lean_object* v___x_1232_; 
v_name_1229_ = lean_ctor_get(v_opt_1228_, 0);
v_defValue_1230_ = lean_ctor_get(v_opt_1228_, 1);
v_map_1231_ = lean_ctor_get(v_opts_1227_, 0);
v___x_1232_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1231_, v_name_1229_);
if (!lean_is_scalar(v___x_1232_))
{
lean_object* v_val_1233_; 
v_val_1233_ = lean_ctor_get(v___x_1232_, 0);
lean_inc(v_val_1233_);
lean_dec_ref_known(v___x_1232_, 1);
if (lean_obj_tag(v_val_1233_) == 3)
{
lean_object* v_v_1234_; 
v_v_1234_ = lean_ctor_get(v_val_1233_, 0);
lean_inc(v_v_1234_);
lean_dec_ref_known(v_val_1233_, 1);
return v_v_1234_;
}
else
{
lean_dec(v_val_1233_);
lean_inc(v_defValue_1230_);
return v_defValue_1230_;
}
}
else
{
lean_inc(v_defValue_1230_);
return v_defValue_1230_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7___boxed(lean_object* v_opts_1235_, lean_object* v_opt_1236_){
_start:
{
lean_object* v_res_1237_; 
v_res_1237_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1235_, v_opt_1236_);
lean_dec_ref(v_opt_1236_);
lean_dec_ref(v_opts_1235_);
return v_res_1237_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6(lean_object* v_e_1238_){
_start:
{
if (lean_ptr_tag(v_e_1238_) == 0)
{
uint8_t v___x_1239_; 
v___x_1239_ = 2;
return v___x_1239_;
}
else
{
uint8_t v___x_1240_; 
v___x_1240_ = 0;
return v___x_1240_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6___boxed(lean_object* v_e_1241_){
_start:
{
uint8_t v_res_1242_; lean_object* v_r_1243_; 
v_res_1242_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6(v_e_1241_);
lean_dec_ref(v_e_1241_);
v_r_1243_ = lean_box(v_res_1242_);
return v_r_1243_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5(size_t v_sz_1244_, size_t v_i_1245_, lean_object* v_bs_1246_){
_start:
{
uint8_t v___x_1247_; 
v___x_1247_ = lean_usize_dec_lt(v_i_1245_, v_sz_1244_);
if (v___x_1247_ == 0)
{
return v_bs_1246_;
}
else
{
lean_object* v_v_1248_; lean_object* v_msg_1249_; lean_object* v___x_1250_; lean_object* v_bs_x27_1251_; size_t v___x_1252_; size_t v___x_1253_; lean_object* v___x_1254_; 
v_v_1248_ = lean_array_uget_borrowed(v_bs_1246_, v_i_1245_);
v_msg_1249_ = lean_ctor_get(v_v_1248_, 1);
lean_inc_ref(v_msg_1249_);
v___x_1250_ = lean_unsigned_to_nat(0u);
v_bs_x27_1251_ = lean_array_uset(v_bs_1246_, v_i_1245_, v___x_1250_);
v___x_1252_ = ((size_t)1ULL);
v___x_1253_ = lean_usize_add(v_i_1245_, v___x_1252_);
v___x_1254_ = lean_array_uset(v_bs_x27_1251_, v_i_1245_, v_msg_1249_);
v_i_1245_ = v___x_1253_;
v_bs_1246_ = v___x_1254_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5___boxed(lean_object* v_sz_1256_, lean_object* v_i_1257_, lean_object* v_bs_1258_){
_start:
{
size_t v_sz_boxed_1259_; size_t v_i_boxed_1260_; lean_object* v_res_1261_; 
v_sz_boxed_1259_ = lean_unbox_usize(v_sz_1256_);
lean_dec(v_sz_1256_);
v_i_boxed_1260_ = lean_unbox_usize(v_i_1257_);
lean_dec(v_i_1257_);
v_res_1261_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5(v_sz_boxed_1259_, v_i_boxed_1260_, v_bs_1258_);
return v_res_1261_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(lean_object* v_oldTraces_1262_, lean_object* v_data_1263_, lean_object* v_ref_1264_, lean_object* v_msg_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_){
_start:
{
lean_object* v_toCold_1271_; lean_object* v_currRecDepth_1272_; lean_object* v_ref_1273_; uint16_t v_optionFlags_1274_; uint8_t v_suppressElabErrors_1275_; uint8_t v_checkDeprecated_1276_; uint8_t v_isRecordingDeps_1277_; lean_object* v_ref_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v_traceState_1281_; lean_object* v_traces_1282_; lean_object* v___x_1283_; size_t v_sz_1284_; size_t v___x_1285_; lean_object* v___x_1286_; lean_object* v_msg_1287_; lean_object* v___y_1288_; uint8_t v___y_1289_; lean_object* v___x_1290_; lean_object* v_traceState_1291_; lean_object* v_env_1292_; lean_object* v_nextMacroScope_1293_; lean_object* v_ngen_1294_; lean_object* v_auxDeclNGen_1295_; lean_object* v_cache_1296_; lean_object* v_recordedDeps_1297_; lean_object* v_messages_1298_; lean_object* v_infoState_1299_; lean_object* v_snapshotTasks_1300_; lean_object* v___x_1302_; uint8_t v_isShared_1303_; uint8_t v_isSharedCheck_1321_; 
v_toCold_1271_ = lean_ctor_get(v___y_1268_, 0);
v_currRecDepth_1272_ = lean_ctor_get(v___y_1268_, 1);
v_ref_1273_ = lean_ctor_get(v___y_1268_, 2);
v_optionFlags_1274_ = lean_ctor_get_uint16(v___y_1268_, sizeof(void*)*3);
v_suppressElabErrors_1275_ = lean_ctor_get_uint8(v___y_1268_, sizeof(void*)*3 + 2);
v_checkDeprecated_1276_ = lean_ctor_get_uint8(v___y_1268_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1277_ = lean_ctor_get_uint8(v___y_1268_, sizeof(void*)*3 + 4);
v_ref_1278_ = l_Lean_replaceRef(v_ref_1264_, v_ref_1273_);
lean_inc(v_currRecDepth_1272_);
lean_inc_ref(v_toCold_1271_);
v___x_1279_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1279_, 0, v_toCold_1271_);
lean_ctor_set(v___x_1279_, 1, v_currRecDepth_1272_);
lean_ctor_set(v___x_1279_, 2, v_ref_1278_);
lean_ctor_set_uint16(v___x_1279_, sizeof(void*)*3, v_optionFlags_1274_);
lean_ctor_set_uint8(v___x_1279_, sizeof(void*)*3 + 2, v_suppressElabErrors_1275_);
lean_ctor_set_uint8(v___x_1279_, sizeof(void*)*3 + 3, v_checkDeprecated_1276_);
lean_ctor_set_uint8(v___x_1279_, sizeof(void*)*3 + 4, v_isRecordingDeps_1277_);
v___x_1280_ = lean_st_ref_get(v___y_1269_);
v_traceState_1281_ = lean_ctor_get(v___x_1280_, 4);
lean_inc_ref(v_traceState_1281_);
lean_dec(v___x_1280_);
v_traces_1282_ = lean_ctor_get(v_traceState_1281_, 0);
lean_inc_ref(v_traces_1282_);
lean_dec_ref(v_traceState_1281_);
v___x_1283_ = l_Lean_PersistentArray_toArray___redArg(v_traces_1282_);
lean_dec_ref(v_traces_1282_);
v_sz_1284_ = lean_array_size(v___x_1283_);
v___x_1285_ = ((size_t)0ULL);
v___x_1286_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5(v_sz_1284_, v___x_1285_, v___x_1283_);
v_msg_1287_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_1287_, 0, v_data_1263_);
lean_ctor_set(v_msg_1287_, 1, v_msg_1265_);
lean_ctor_set(v_msg_1287_, 2, v___x_1286_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1_spec__1(v_msg_1287_, v___y_1266_, v___y_1267_, v___x_1279_, v___y_1269_);
v___y_1288_ = _res.v0;
v___y_1289_ = _res.v1;
}
lean_dec_ref_known(v___x_1279_, 3);
v___x_1290_ = lean_st_ref_take(v___y_1269_);
v_traceState_1291_ = lean_ctor_get(v___x_1290_, 4);
v_env_1292_ = lean_ctor_get(v___x_1290_, 0);
v_nextMacroScope_1293_ = lean_ctor_get(v___x_1290_, 1);
v_ngen_1294_ = lean_ctor_get(v___x_1290_, 2);
v_auxDeclNGen_1295_ = lean_ctor_get(v___x_1290_, 3);
v_cache_1296_ = lean_ctor_get(v___x_1290_, 5);
v_recordedDeps_1297_ = lean_ctor_get(v___x_1290_, 6);
v_messages_1298_ = lean_ctor_get(v___x_1290_, 7);
v_infoState_1299_ = lean_ctor_get(v___x_1290_, 8);
v_snapshotTasks_1300_ = lean_ctor_get(v___x_1290_, 9);
v_isSharedCheck_1321_ = !lean_is_exclusive(v___x_1290_);
if (v_isSharedCheck_1321_ == 0)
{
v___x_1302_ = v___x_1290_;
v_isShared_1303_ = v_isSharedCheck_1321_;
goto v_resetjp_1301_;
}
else
{
lean_inc(v_snapshotTasks_1300_);
lean_inc(v_infoState_1299_);
lean_inc(v_messages_1298_);
lean_inc(v_recordedDeps_1297_);
lean_inc(v_cache_1296_);
lean_inc(v_traceState_1291_);
lean_inc(v_auxDeclNGen_1295_);
lean_inc(v_ngen_1294_);
lean_inc(v_nextMacroScope_1293_);
lean_inc(v_env_1292_);
lean_dec(v___x_1290_);
v___x_1302_ = lean_box(0);
v_isShared_1303_ = v_isSharedCheck_1321_;
goto v_resetjp_1301_;
}
v_resetjp_1301_:
{
uint64_t v_tid_1304_; lean_object* v___x_1306_; uint8_t v_isShared_1307_; uint8_t v_isSharedCheck_1319_; 
v_tid_1304_ = lean_ctor_get_uint64(v_traceState_1291_, sizeof(void*)*1);
v_isSharedCheck_1319_ = !lean_is_exclusive(v_traceState_1291_);
if (v_isSharedCheck_1319_ == 0)
{
lean_object* v_unused_1320_; 
v_unused_1320_ = lean_ctor_get(v_traceState_1291_, 0);
lean_dec(v_unused_1320_);
v___x_1306_ = v_traceState_1291_;
v_isShared_1307_ = v_isSharedCheck_1319_;
goto v_resetjp_1305_;
}
else
{
lean_dec(v_traceState_1291_);
v___x_1306_ = lean_box(0);
v_isShared_1307_ = v_isSharedCheck_1319_;
goto v_resetjp_1305_;
}
v_resetjp_1305_:
{
lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1312_; 
v___x_1308_ = lean_box(0);
v___x_1309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1309_, 0, v_ref_1264_);
lean_ctor_set(v___x_1309_, 1, v___y_1288_);
v___x_1310_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_1262_, v___x_1309_);
if (v_isShared_1307_ == 0)
{
lean_ctor_set(v___x_1306_, 0, v___x_1310_);
v___x_1312_ = v___x_1306_;
goto v_reusejp_1311_;
}
else
{
lean_object* v_reuseFailAlloc_1318_; 
v_reuseFailAlloc_1318_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1318_, 0, v___x_1310_);
lean_ctor_set_uint64(v_reuseFailAlloc_1318_, sizeof(void*)*1, v_tid_1304_);
v___x_1312_ = v_reuseFailAlloc_1318_;
goto v_reusejp_1311_;
}
v_reusejp_1311_:
{
lean_object* v___x_1314_; 
if (v_isShared_1303_ == 0)
{
lean_ctor_set(v___x_1302_, 4, v___x_1312_);
v___x_1314_ = v___x_1302_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1317_; 
v_reuseFailAlloc_1317_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1317_, 0, v_env_1292_);
lean_ctor_set(v_reuseFailAlloc_1317_, 1, v_nextMacroScope_1293_);
lean_ctor_set(v_reuseFailAlloc_1317_, 2, v_ngen_1294_);
lean_ctor_set(v_reuseFailAlloc_1317_, 3, v_auxDeclNGen_1295_);
lean_ctor_set(v_reuseFailAlloc_1317_, 4, v___x_1312_);
lean_ctor_set(v_reuseFailAlloc_1317_, 5, v_cache_1296_);
lean_ctor_set(v_reuseFailAlloc_1317_, 6, v_recordedDeps_1297_);
lean_ctor_set(v_reuseFailAlloc_1317_, 7, v_messages_1298_);
lean_ctor_set(v_reuseFailAlloc_1317_, 8, v_infoState_1299_);
lean_ctor_set(v_reuseFailAlloc_1317_, 9, v_snapshotTasks_1300_);
v___x_1314_ = v_reuseFailAlloc_1317_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
lean_object* v___x_1315_; uint8_t v_tag_1316_; 
v___x_1315_ = lean_st_ref_put(v___y_1269_, v___x_1314_);
v_tag_1316_ = 0;
struct lean_results_1 _res = {v___x_1308_, v_tag_1316_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg___boxed(lean_object* v_oldTraces_1322_, lean_object* v_data_1323_, lean_object* v_ref_1324_, lean_object* v_msg_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_){
_start:
{
lean_object* v_res_1331_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(v_oldTraces_1322_, v_data_1323_, v_ref_1324_, v_msg_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_);
v_res_1331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1331_, 0, _res.v0);
}
lean_dec(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec(v___y_1327_);
lean_dec_ref(v___y_1326_);
return v_res_1331_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1(void){
_start:
{
lean_object* v___x_1333_; lean_object* v___x_1334_; 
v___x_1333_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__0));
v___x_1334_ = l_Lean_stringToMessageData(v___x_1333_);
return v___x_1334_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(lean_object* v_cls_1335_, uint8_t v_collapsed_1336_, lean_object* v_tag_1337_, lean_object* v_opts_1338_, uint8_t v_clsEnabled_1339_, lean_object* v_oldTraces_1340_, lean_object* v_msg_1341_, lean_object* v_resStartStop_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_){
_start:
{
lean_object* v_fst_1355_; lean_object* v_snd_1356_; lean_object* v___y_1358_; lean_object* v___y_1359_; lean_object* v_data_1360_; lean_object* v_fst_1365_; lean_object* v_snd_1366_; lean_object* v___x_1367_; uint8_t v___x_1368_; lean_object* v___y_1370_; lean_object* v_a_1371_; uint8_t v___y_1386_; double v___y_1419_; 
v_fst_1355_ = lean_ctor_get(v_resStartStop_1342_, 0);
lean_inc(v_fst_1355_);
v_snd_1356_ = lean_ctor_get(v_resStartStop_1342_, 1);
lean_inc(v_snd_1356_);
lean_dec_ref(v_resStartStop_1342_);
v_fst_1365_ = lean_ctor_get(v_snd_1356_, 0);
lean_inc(v_fst_1365_);
v_snd_1366_ = lean_ctor_get(v_snd_1356_, 1);
lean_inc(v_snd_1366_);
lean_dec(v_snd_1356_);
v___x_1367_ = l_Lean_trace_profiler;
v___x_1368_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1338_, v___x_1367_);
if (v___x_1368_ == 0)
{
v___y_1386_ = v___x_1368_;
goto v___jp_1385_;
}
else
{
lean_object* v___x_1424_; uint8_t v___x_1425_; 
v___x_1424_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1425_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1338_, v___x_1424_);
if (v___x_1425_ == 0)
{
lean_object* v___x_1426_; lean_object* v___x_1427_; double v___x_1428_; double v___x_1429_; double v___x_1430_; 
v___x_1426_ = l_Lean_trace_profiler_threshold;
v___x_1427_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1338_, v___x_1426_);
v___x_1428_ = lean_float_of_nat(v___x_1427_);
lean_dec(v___x_1427_);
v___x_1429_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1430_ = lean_float_div(v___x_1428_, v___x_1429_);
v___y_1419_ = v___x_1430_;
goto v___jp_1418_;
}
else
{
lean_object* v___x_1431_; lean_object* v___x_1432_; double v___x_1433_; 
v___x_1431_ = l_Lean_trace_profiler_threshold;
v___x_1432_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1338_, v___x_1431_);
v___x_1433_ = lean_float_of_nat(v___x_1432_);
lean_dec(v___x_1432_);
v___y_1419_ = v___x_1433_;
goto v___jp_1418_;
}
}
v___jp_1357_:
{
lean_object* v___y_1361_; uint8_t v___y_1362_; 
lean_inc(v___y_1359_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(v_oldTraces_1340_, v_data_1360_, v___y_1359_, v___y_1358_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_);
v___y_1361_ = _res.v0;
v___y_1362_ = _res.v1;
}
if (v___y_1362_ == 0)
{
lean_object* v___y_1363_; uint8_t v___y_1364_; 
lean_dec(v___y_1361_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_fst_1355_);
v___y_1363_ = _res.v0;
v___y_1364_ = _res.v1;
}
lean_dec(v_fst_1355_);
struct lean_results_1 _res = {v___y_1363_, v___y_1364_};
return _res;
}
else
{
lean_dec(v_fst_1355_);
struct lean_results_1 _res = {v___y_1361_, v___y_1362_};
return _res;
}
}
v___jp_1369_:
{
uint8_t v_result_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; double v___x_1375_; lean_object* v_data_1376_; 
v_result_1372_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6(v_fst_1355_);
v___x_1373_ = lean_box(v_result_1372_);
v___x_1374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1374_, 0, v___x_1373_);
v___x_1375_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1337_);
lean_inc_ref(v___x_1374_);
lean_inc(v_cls_1335_);
v_data_1376_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1376_, 0, v_cls_1335_);
lean_ctor_set(v_data_1376_, 1, v___x_1374_);
lean_ctor_set(v_data_1376_, 2, v_tag_1337_);
lean_ctor_set_float(v_data_1376_, sizeof(void*)*3, v___x_1375_);
lean_ctor_set_float(v_data_1376_, sizeof(void*)*3 + 8, v___x_1375_);
lean_ctor_set_uint8(v_data_1376_, sizeof(void*)*3 + 16, v_collapsed_1336_);
if (v___x_1368_ == 0)
{
lean_dec_ref_known(v___x_1374_, 1);
lean_dec(v_snd_1366_);
lean_dec(v_fst_1365_);
lean_dec_ref(v_tag_1337_);
lean_dec(v_cls_1335_);
v___y_1358_ = v_a_1371_;
v___y_1359_ = v___y_1370_;
v_data_1360_ = v_data_1376_;
goto v___jp_1357_;
}
else
{
lean_object* v_data_1377_; double v___x_1378_; double v___x_1379_; 
lean_dec_ref_known(v_data_1376_, 3);
v_data_1377_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1377_, 0, v_cls_1335_);
lean_ctor_set(v_data_1377_, 1, v___x_1374_);
lean_ctor_set(v_data_1377_, 2, v_tag_1337_);
v___x_1378_ = lean_unbox_float(v_fst_1365_);
lean_dec(v_fst_1365_);
lean_ctor_set_float(v_data_1377_, sizeof(void*)*3, v___x_1378_);
v___x_1379_ = lean_unbox_float(v_snd_1366_);
lean_dec(v_snd_1366_);
lean_ctor_set_float(v_data_1377_, sizeof(void*)*3 + 8, v___x_1379_);
lean_ctor_set_uint8(v_data_1377_, sizeof(void*)*3 + 16, v_collapsed_1336_);
v___y_1358_ = v_a_1371_;
v___y_1359_ = v___y_1370_;
v_data_1360_ = v_data_1377_;
goto v___jp_1357_;
}
}
v___jp_1380_:
{
lean_object* v_ref_1381_; lean_object* v___x_1382_; 
v_ref_1381_ = lean_ctor_get(v___y_1352_, 2);
lean_inc(v___y_1353_);
lean_inc_ref(v___y_1352_);
lean_inc(v___y_1351_);
lean_inc_ref(v___y_1350_);
lean_inc(v___y_1349_);
lean_inc_ref(v___y_1348_);
lean_inc(v___y_1347_);
lean_inc_ref(v___y_1346_);
lean_inc(v___y_1345_);
lean_inc(v___y_1344_);
lean_inc_ref(v___y_1343_);
lean_inc(v_fst_1355_);
v___x_1382_ = lean_apply_13(v_msg_1341_, v_fst_1355_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, lean_box(0));
if (lean_ptr_tag(v___x_1382_) == 0)
{
lean_object* v_a_1383_; 
v_a_1383_ = lean_ctor_get(v___x_1382_, 0);
lean_inc(v_a_1383_);
lean_dec_ref_known(v___x_1382_, 1);
v___y_1370_ = v_ref_1381_;
v_a_1371_ = v_a_1383_;
goto v___jp_1369_;
}
else
{
lean_object* v___x_1384_; 
lean_dec_ref_known(v___x_1382_, 1);
v___x_1384_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1);
v___y_1370_ = v_ref_1381_;
v_a_1371_ = v___x_1384_;
goto v___jp_1369_;
}
}
v___jp_1385_:
{
if (v_clsEnabled_1339_ == 0)
{
if (v___y_1386_ == 0)
{
lean_object* v___x_1387_; lean_object* v_traceState_1388_; lean_object* v_env_1389_; lean_object* v_nextMacroScope_1390_; lean_object* v_ngen_1391_; lean_object* v_auxDeclNGen_1392_; lean_object* v_cache_1393_; lean_object* v_recordedDeps_1394_; lean_object* v_messages_1395_; lean_object* v_infoState_1396_; lean_object* v_snapshotTasks_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1417_; 
lean_dec(v_snd_1366_);
lean_dec(v_fst_1365_);
lean_dec_ref(v_msg_1341_);
lean_dec_ref(v_tag_1337_);
lean_dec(v_cls_1335_);
v___x_1387_ = lean_st_ref_take(v___y_1353_);
v_traceState_1388_ = lean_ctor_get(v___x_1387_, 4);
v_env_1389_ = lean_ctor_get(v___x_1387_, 0);
v_nextMacroScope_1390_ = lean_ctor_get(v___x_1387_, 1);
v_ngen_1391_ = lean_ctor_get(v___x_1387_, 2);
v_auxDeclNGen_1392_ = lean_ctor_get(v___x_1387_, 3);
v_cache_1393_ = lean_ctor_get(v___x_1387_, 5);
v_recordedDeps_1394_ = lean_ctor_get(v___x_1387_, 6);
v_messages_1395_ = lean_ctor_get(v___x_1387_, 7);
v_infoState_1396_ = lean_ctor_get(v___x_1387_, 8);
v_snapshotTasks_1397_ = lean_ctor_get(v___x_1387_, 9);
v_isSharedCheck_1417_ = !lean_is_exclusive(v___x_1387_);
if (v_isSharedCheck_1417_ == 0)
{
v___x_1399_ = v___x_1387_;
v_isShared_1400_ = v_isSharedCheck_1417_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_snapshotTasks_1397_);
lean_inc(v_infoState_1396_);
lean_inc(v_messages_1395_);
lean_inc(v_recordedDeps_1394_);
lean_inc(v_cache_1393_);
lean_inc(v_traceState_1388_);
lean_inc(v_auxDeclNGen_1392_);
lean_inc(v_ngen_1391_);
lean_inc(v_nextMacroScope_1390_);
lean_inc(v_env_1389_);
lean_dec(v___x_1387_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1417_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
uint64_t v_tid_1401_; lean_object* v_traces_1402_; lean_object* v___x_1404_; uint8_t v_isShared_1405_; uint8_t v_isSharedCheck_1416_; 
v_tid_1401_ = lean_ctor_get_uint64(v_traceState_1388_, sizeof(void*)*1);
v_traces_1402_ = lean_ctor_get(v_traceState_1388_, 0);
v_isSharedCheck_1416_ = !lean_is_exclusive(v_traceState_1388_);
if (v_isSharedCheck_1416_ == 0)
{
v___x_1404_ = v_traceState_1388_;
v_isShared_1405_ = v_isSharedCheck_1416_;
goto v_resetjp_1403_;
}
else
{
lean_inc(v_traces_1402_);
lean_dec(v_traceState_1388_);
v___x_1404_ = lean_box(0);
v_isShared_1405_ = v_isSharedCheck_1416_;
goto v_resetjp_1403_;
}
v_resetjp_1403_:
{
lean_object* v___x_1406_; lean_object* v___x_1408_; 
v___x_1406_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1340_, v_traces_1402_);
lean_dec_ref(v_traces_1402_);
if (v_isShared_1405_ == 0)
{
lean_ctor_set(v___x_1404_, 0, v___x_1406_);
v___x_1408_ = v___x_1404_;
goto v_reusejp_1407_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v___x_1406_);
lean_ctor_set_uint64(v_reuseFailAlloc_1415_, sizeof(void*)*1, v_tid_1401_);
v___x_1408_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1407_;
}
v_reusejp_1407_:
{
lean_object* v___x_1410_; 
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 4, v___x_1408_);
v___x_1410_ = v___x_1399_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v_env_1389_);
lean_ctor_set(v_reuseFailAlloc_1414_, 1, v_nextMacroScope_1390_);
lean_ctor_set(v_reuseFailAlloc_1414_, 2, v_ngen_1391_);
lean_ctor_set(v_reuseFailAlloc_1414_, 3, v_auxDeclNGen_1392_);
lean_ctor_set(v_reuseFailAlloc_1414_, 4, v___x_1408_);
lean_ctor_set(v_reuseFailAlloc_1414_, 5, v_cache_1393_);
lean_ctor_set(v_reuseFailAlloc_1414_, 6, v_recordedDeps_1394_);
lean_ctor_set(v_reuseFailAlloc_1414_, 7, v_messages_1395_);
lean_ctor_set(v_reuseFailAlloc_1414_, 8, v_infoState_1396_);
lean_ctor_set(v_reuseFailAlloc_1414_, 9, v_snapshotTasks_1397_);
v___x_1410_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
lean_object* v___x_1411_; lean_object* v___y_1412_; uint8_t v___y_1413_; 
v___x_1411_ = lean_st_ref_put(v___y_1353_, v___x_1410_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_fst_1355_);
v___y_1412_ = _res.v0;
v___y_1413_ = _res.v1;
}
lean_dec(v_fst_1355_);
struct lean_results_1 _res = {v___y_1412_, v___y_1413_};
return _res;
}
}
}
}
}
else
{
goto v___jp_1380_;
}
}
else
{
goto v___jp_1380_;
}
}
v___jp_1418_:
{
double v___x_1420_; double v___x_1421_; double v___x_1422_; uint8_t v___x_1423_; 
v___x_1420_ = lean_unbox_float(v_snd_1366_);
v___x_1421_ = lean_unbox_float(v_fst_1365_);
v___x_1422_ = lean_float_sub(v___x_1420_, v___x_1421_);
v___x_1423_ = lean_float_decLt(v___y_1419_, v___x_1422_);
v___y_1386_ = v___x_1423_;
goto v___jp_1385_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___boxed(lean_object** _args){
lean_object* v_cls_1434_ = _args[0];
lean_object* v_collapsed_1435_ = _args[1];
lean_object* v_tag_1436_ = _args[2];
lean_object* v_opts_1437_ = _args[3];
lean_object* v_clsEnabled_1438_ = _args[4];
lean_object* v_oldTraces_1439_ = _args[5];
lean_object* v_msg_1440_ = _args[6];
lean_object* v_resStartStop_1441_ = _args[7];
lean_object* v___y_1442_ = _args[8];
lean_object* v___y_1443_ = _args[9];
lean_object* v___y_1444_ = _args[10];
lean_object* v___y_1445_ = _args[11];
lean_object* v___y_1446_ = _args[12];
lean_object* v___y_1447_ = _args[13];
lean_object* v___y_1448_ = _args[14];
lean_object* v___y_1449_ = _args[15];
lean_object* v___y_1450_ = _args[16];
lean_object* v___y_1451_ = _args[17];
lean_object* v___y_1452_ = _args[18];
lean_object* v___y_1453_ = _args[19];
_start:
{
uint8_t v_collapsed_boxed_1454_; uint8_t v_clsEnabled_boxed_1455_; lean_object* v_res_1456_; 
v_collapsed_boxed_1454_ = lean_unbox(v_collapsed_1435_);
v_clsEnabled_boxed_1455_ = lean_unbox(v_clsEnabled_1438_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(v_cls_1434_, v_collapsed_boxed_1454_, v_tag_1436_, v_opts_1437_, v_clsEnabled_boxed_1455_, v_oldTraces_1439_, v_msg_1440_, v_resStartStop_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_, v___y_1452_);
v_res_1456_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1456_, 0, _res.v0);
}
lean_dec(v___y_1452_);
lean_dec_ref(v___y_1451_);
lean_dec(v___y_1450_);
lean_dec_ref(v___y_1449_);
lean_dec(v___y_1448_);
lean_dec_ref(v___y_1447_);
lean_dec(v___y_1446_);
lean_dec_ref(v___y_1445_);
lean_dec(v___y_1444_);
lean_dec(v___y_1443_);
lean_dec_ref(v___y_1442_);
lean_dec_ref(v_opts_1437_);
return v_res_1456_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers(lean_object* v_a_1460_, lean_object* v_a_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_, lean_object* v_a_1470_){
_start:
{
lean_object* v___f_1472_; lean_object* v___x_1473_; lean_object* v_eprBvProblem_1474_; lean_object* v_sortInfo_1475_; lean_object* v_sortMap_1476_; lean_object* v_predInfo_1477_; lean_object* v_funInfo_1478_; lean_object* v_groundFacts_1479_; lean_object* v_quantifiedFacts_1480_; lean_object* v_introduced_1481_; lean_object* v___x_1483_; uint8_t v_isShared_1484_; uint8_t v_isSharedCheck_1606_; 
v___f_1472_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__0));
v___x_1473_ = lean_st_ref_get(v_a_1461_);
v_eprBvProblem_1474_ = lean_ctor_get(v___x_1473_, 4);
lean_inc_ref(v_eprBvProblem_1474_);
lean_dec(v___x_1473_);
v_sortInfo_1475_ = lean_ctor_get(v_eprBvProblem_1474_, 0);
v_sortMap_1476_ = lean_ctor_get(v_eprBvProblem_1474_, 1);
v_predInfo_1477_ = lean_ctor_get(v_eprBvProblem_1474_, 2);
v_funInfo_1478_ = lean_ctor_get(v_eprBvProblem_1474_, 3);
v_groundFacts_1479_ = lean_ctor_get(v_eprBvProblem_1474_, 4);
v_quantifiedFacts_1480_ = lean_ctor_get(v_eprBvProblem_1474_, 5);
v_introduced_1481_ = lean_ctor_get(v_eprBvProblem_1474_, 6);
v_isSharedCheck_1606_ = !lean_is_exclusive(v_eprBvProblem_1474_);
if (v_isSharedCheck_1606_ == 0)
{
v___x_1483_ = v_eprBvProblem_1474_;
v_isShared_1484_ = v_isSharedCheck_1606_;
goto v_resetjp_1482_;
}
else
{
lean_inc(v_introduced_1481_);
lean_inc(v_quantifiedFacts_1480_);
lean_inc(v_groundFacts_1479_);
lean_inc(v_funInfo_1478_);
lean_inc(v_predInfo_1477_);
lean_inc(v_sortMap_1476_);
lean_inc(v_sortInfo_1475_);
lean_dec(v_eprBvProblem_1474_);
v___x_1483_ = lean_box(0);
v_isShared_1484_ = v_isSharedCheck_1606_;
goto v_resetjp_1482_;
}
v_resetjp_1482_:
{
lean_object* v_facts_1486_; lean_object* v___y_1487_; lean_object* v___x_1508_; lean_object* v___x_1509_; uint8_t v___x_1510_; 
v___x_1508_ = lean_array_get_size(v_quantifiedFacts_1480_);
v___x_1509_ = lean_unsigned_to_nat(0u);
v___x_1510_ = lean_nat_dec_eq(v___x_1508_, v___x_1509_);
if (v___x_1510_ == 0)
{
lean_object* v_toCold_1511_; lean_object* v_options_1512_; lean_object* v_inheritedTraceOptions_1513_; uint8_t v_hasTrace_1514_; lean_object* v___f_1515_; 
v_toCold_1511_ = lean_ctor_get(v_a_1469_, 0);
v_options_1512_ = lean_ctor_get(v_toCold_1511_, 2);
v_inheritedTraceOptions_1513_ = lean_ctor_get(v_toCold_1511_, 11);
v_hasTrace_1514_ = lean_ctor_get_uint8(v_options_1512_, sizeof(void*)*1);
v___f_1515_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1___boxed), 17, 1);
lean_closure_set(v___f_1515_, 0, v_quantifiedFacts_1480_);
if (v_hasTrace_1514_ == 0)
{
lean_object* v___y_1516_; uint8_t v___y_1517_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v___f_1515_, v_a_1460_, v_a_1461_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_, v_a_1468_, v_a_1469_, v_a_1470_);
v___y_1516_ = _res.v0;
v___y_1517_ = _res.v1;
}
if (v___y_1517_ == 0)
{
v_facts_1486_ = v___y_1516_;
v___y_1487_ = v_a_1461_;
goto v___jp_1485_;
}
else
{
uint8_t v_tag_1518_; 
lean_del_object(v___x_1483_);
lean_dec_ref(v_introduced_1481_);
lean_dec_ref(v_groundFacts_1479_);
lean_dec_ref(v_funInfo_1478_);
lean_dec_ref(v_predInfo_1477_);
lean_dec_ref(v_sortMap_1476_);
lean_dec_ref(v_sortInfo_1475_);
v_tag_1518_ = 1;
struct lean_results_1 _res = {v___y_1516_, v_tag_1518_};
return _res;
}
}
else
{
lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; uint8_t v___x_1522_; lean_object* v___y_1524_; lean_object* v___y_1525_; lean_object* v_a_1526_; lean_object* v___y_1540_; lean_object* v___y_1541_; lean_object* v_a_1542_; 
v___x_1519_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8));
v___x_1520_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_1521_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11);
v___x_1522_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1513_, v_options_1512_, v___x_1521_);
if (v___x_1522_ == 0)
{
lean_object* v___x_1599_; uint8_t v___x_1600_; 
v___x_1599_ = l_Lean_trace_profiler;
v___x_1600_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_1512_, v___x_1599_);
if (v___x_1600_ == 0)
{
lean_object* v___y_1601_; uint8_t v___y_1602_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v___f_1515_, v_a_1460_, v_a_1461_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_, v_a_1468_, v_a_1469_, v_a_1470_);
v___y_1601_ = _res.v0;
v___y_1602_ = _res.v1;
}
if (v___y_1602_ == 0)
{
v_facts_1486_ = v___y_1601_;
v___y_1487_ = v_a_1461_;
goto v___jp_1485_;
}
else
{
uint8_t v_tag_1603_; 
lean_del_object(v___x_1483_);
lean_dec_ref(v_introduced_1481_);
lean_dec_ref(v_groundFacts_1479_);
lean_dec_ref(v_funInfo_1478_);
lean_dec_ref(v_predInfo_1477_);
lean_dec_ref(v_sortMap_1476_);
lean_dec_ref(v_sortInfo_1475_);
v_tag_1603_ = 1;
struct lean_results_1 _res = {v___y_1601_, v_tag_1603_};
return _res;
}
}
else
{
lean_del_object(v___x_1483_);
goto v___jp_1552_;
}
}
else
{
lean_del_object(v___x_1483_);
goto v___jp_1552_;
}
v___jp_1523_:
{
lean_object* v___x_1527_; double v___x_1528_; double v___x_1529_; double v___x_1530_; double v___x_1531_; double v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; 
v___x_1527_ = lean_io_mono_nanos_now();
v___x_1528_ = lean_float_of_nat(v___y_1524_);
lean_dec(v___y_1524_);
v___x_1529_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1530_ = lean_float_div(v___x_1528_, v___x_1529_);
v___x_1531_ = lean_float_of_nat(v___x_1527_);
lean_dec(v___x_1527_);
v___x_1532_ = lean_float_div(v___x_1531_, v___x_1529_);
v___x_1533_ = lean_box_float(v___x_1530_);
v___x_1534_ = lean_box_float(v___x_1532_);
v___x_1535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1535_, 0, v___x_1533_);
lean_ctor_set(v___x_1535_, 1, v___x_1534_);
v___x_1536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1536_, 0, v_a_1526_);
lean_ctor_set(v___x_1536_, 1, v___x_1535_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(v___x_1519_, v_hasTrace_1514_, v___x_1520_, v_options_1512_, v___x_1522_, v___y_1525_, v___f_1472_, v___x_1536_, v_a_1460_, v_a_1461_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_, v_a_1468_, v_a_1469_, v_a_1470_);
}
v___jp_1539_:
{
lean_object* v___x_1543_; double v___x_1544_; double v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; 
v___x_1543_ = lean_io_get_num_heartbeats();
v___x_1544_ = lean_float_of_nat(v___y_1540_);
lean_dec(v___y_1540_);
v___x_1545_ = lean_float_of_nat(v___x_1543_);
lean_dec(v___x_1543_);
v___x_1546_ = lean_box_float(v___x_1544_);
v___x_1547_ = lean_box_float(v___x_1545_);
v___x_1548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1548_, 0, v___x_1546_);
lean_ctor_set(v___x_1548_, 1, v___x_1547_);
v___x_1549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1549_, 0, v_a_1542_);
lean_ctor_set(v___x_1549_, 1, v___x_1548_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(v___x_1519_, v_hasTrace_1514_, v___x_1520_, v_options_1512_, v___x_1522_, v___y_1541_, v___f_1472_, v___x_1549_, v_a_1460_, v_a_1461_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_, v_a_1468_, v_a_1469_, v_a_1470_);
}
v___jp_1552_:
{
lean_object* v___y_1553_; uint8_t v___y_1554_; lean_object* v___x_1555_; uint8_t v___x_1556_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v_a_1470_);
v___y_1553_ = _res.v0;
v___y_1554_ = _res.v1;
}
v___x_1555_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1556_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_1512_, v___x_1555_);
if (v___x_1556_ == 0)
{
lean_object* v___x_1557_; lean_object* v___y_1558_; uint8_t v___y_1559_; 
v___x_1557_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v___f_1515_, v_a_1460_, v_a_1461_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_, v_a_1468_, v_a_1469_, v_a_1470_);
v___y_1558_ = _res.v0;
v___y_1559_ = _res.v1;
}
if (v___y_1559_ == 0)
{
lean_object* v___x_1560_; lean_object* v_caches_1561_; lean_object* v_typeAnalysis_1562_; lean_object* v_target_1563_; lean_object* v_hypotheses_1564_; uint8_t v_didChange_1565_; lean_object* v___x_1567_; uint8_t v_isShared_1568_; uint8_t v_isSharedCheck_1575_; 
v___x_1560_ = lean_st_ref_take(v_a_1461_);
v_caches_1561_ = lean_ctor_get(v___x_1560_, 0);
v_typeAnalysis_1562_ = lean_ctor_get(v___x_1560_, 1);
v_target_1563_ = lean_ctor_get(v___x_1560_, 2);
v_hypotheses_1564_ = lean_ctor_get(v___x_1560_, 3);
v_didChange_1565_ = lean_ctor_get_uint8(v___x_1560_, sizeof(void*)*5);
v_isSharedCheck_1575_ = !lean_is_exclusive(v___x_1560_);
if (v_isSharedCheck_1575_ == 0)
{
lean_object* v_unused_1576_; 
v_unused_1576_ = lean_ctor_get(v___x_1560_, 4);
lean_dec(v_unused_1576_);
v___x_1567_ = v___x_1560_;
v_isShared_1568_ = v_isSharedCheck_1575_;
goto v_resetjp_1566_;
}
else
{
lean_inc(v_hypotheses_1564_);
lean_inc(v_target_1563_);
lean_inc(v_typeAnalysis_1562_);
lean_inc(v_caches_1561_);
lean_dec(v___x_1560_);
v___x_1567_ = lean_box(0);
v_isShared_1568_ = v_isSharedCheck_1575_;
goto v_resetjp_1566_;
}
v_resetjp_1566_:
{
lean_object* v___x_1569_; lean_object* v___x_1571_; 
v___x_1569_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1569_, 0, v_sortInfo_1475_);
lean_ctor_set(v___x_1569_, 1, v_sortMap_1476_);
lean_ctor_set(v___x_1569_, 2, v_predInfo_1477_);
lean_ctor_set(v___x_1569_, 3, v_funInfo_1478_);
lean_ctor_set(v___x_1569_, 4, v_groundFacts_1479_);
lean_ctor_set(v___x_1569_, 5, v___y_1558_);
lean_ctor_set(v___x_1569_, 6, v_introduced_1481_);
if (v_isShared_1568_ == 0)
{
lean_ctor_set(v___x_1567_, 4, v___x_1569_);
v___x_1571_ = v___x_1567_;
goto v_reusejp_1570_;
}
else
{
lean_object* v_reuseFailAlloc_1574_; 
v_reuseFailAlloc_1574_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1574_, 0, v_caches_1561_);
lean_ctor_set(v_reuseFailAlloc_1574_, 1, v_typeAnalysis_1562_);
lean_ctor_set(v_reuseFailAlloc_1574_, 2, v_target_1563_);
lean_ctor_set(v_reuseFailAlloc_1574_, 3, v_hypotheses_1564_);
lean_ctor_set(v_reuseFailAlloc_1574_, 4, v___x_1569_);
lean_ctor_set_uint8(v_reuseFailAlloc_1574_, sizeof(void*)*5, v_didChange_1565_);
v___x_1571_ = v_reuseFailAlloc_1574_;
goto v_reusejp_1570_;
}
v_reusejp_1570_:
{
lean_object* v___x_1572_; lean_object* v___x_1573_; 
v___x_1572_ = lean_st_ref_put(v_a_1461_, v___x_1571_);
v___x_1573_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1));
v___y_1524_ = v___x_1557_;
v___y_1525_ = v___y_1553_;
v_a_1526_ = v___x_1573_;
goto v___jp_1523_;
}
}
}
else
{
lean_object* v___x_1577_; 
lean_dec_ref(v_introduced_1481_);
lean_dec_ref(v_groundFacts_1479_);
lean_dec_ref(v_funInfo_1478_);
lean_dec_ref(v_predInfo_1477_);
lean_dec_ref(v_sortMap_1476_);
lean_dec_ref(v_sortInfo_1475_);
v___x_1577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1577_, 0, v___y_1558_);
v___y_1524_ = v___x_1557_;
v___y_1525_ = v___y_1553_;
v_a_1526_ = v___x_1577_;
goto v___jp_1523_;
}
}
else
{
lean_object* v___x_1578_; lean_object* v___y_1579_; uint8_t v___y_1580_; 
v___x_1578_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v___f_1515_, v_a_1460_, v_a_1461_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_, v_a_1468_, v_a_1469_, v_a_1470_);
v___y_1579_ = _res.v0;
v___y_1580_ = _res.v1;
}
if (v___y_1580_ == 0)
{
lean_object* v___x_1581_; lean_object* v_caches_1582_; lean_object* v_typeAnalysis_1583_; lean_object* v_target_1584_; lean_object* v_hypotheses_1585_; uint8_t v_didChange_1586_; lean_object* v___x_1588_; uint8_t v_isShared_1589_; uint8_t v_isSharedCheck_1596_; 
v___x_1581_ = lean_st_ref_take(v_a_1461_);
v_caches_1582_ = lean_ctor_get(v___x_1581_, 0);
v_typeAnalysis_1583_ = lean_ctor_get(v___x_1581_, 1);
v_target_1584_ = lean_ctor_get(v___x_1581_, 2);
v_hypotheses_1585_ = lean_ctor_get(v___x_1581_, 3);
v_didChange_1586_ = lean_ctor_get_uint8(v___x_1581_, sizeof(void*)*5);
v_isSharedCheck_1596_ = !lean_is_exclusive(v___x_1581_);
if (v_isSharedCheck_1596_ == 0)
{
lean_object* v_unused_1597_; 
v_unused_1597_ = lean_ctor_get(v___x_1581_, 4);
lean_dec(v_unused_1597_);
v___x_1588_ = v___x_1581_;
v_isShared_1589_ = v_isSharedCheck_1596_;
goto v_resetjp_1587_;
}
else
{
lean_inc(v_hypotheses_1585_);
lean_inc(v_target_1584_);
lean_inc(v_typeAnalysis_1583_);
lean_inc(v_caches_1582_);
lean_dec(v___x_1581_);
v___x_1588_ = lean_box(0);
v_isShared_1589_ = v_isSharedCheck_1596_;
goto v_resetjp_1587_;
}
v_resetjp_1587_:
{
lean_object* v___x_1590_; lean_object* v___x_1592_; 
v___x_1590_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1590_, 0, v_sortInfo_1475_);
lean_ctor_set(v___x_1590_, 1, v_sortMap_1476_);
lean_ctor_set(v___x_1590_, 2, v_predInfo_1477_);
lean_ctor_set(v___x_1590_, 3, v_funInfo_1478_);
lean_ctor_set(v___x_1590_, 4, v_groundFacts_1479_);
lean_ctor_set(v___x_1590_, 5, v___y_1579_);
lean_ctor_set(v___x_1590_, 6, v_introduced_1481_);
if (v_isShared_1589_ == 0)
{
lean_ctor_set(v___x_1588_, 4, v___x_1590_);
v___x_1592_ = v___x_1588_;
goto v_reusejp_1591_;
}
else
{
lean_object* v_reuseFailAlloc_1595_; 
v_reuseFailAlloc_1595_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1595_, 0, v_caches_1582_);
lean_ctor_set(v_reuseFailAlloc_1595_, 1, v_typeAnalysis_1583_);
lean_ctor_set(v_reuseFailAlloc_1595_, 2, v_target_1584_);
lean_ctor_set(v_reuseFailAlloc_1595_, 3, v_hypotheses_1585_);
lean_ctor_set(v_reuseFailAlloc_1595_, 4, v___x_1590_);
lean_ctor_set_uint8(v_reuseFailAlloc_1595_, sizeof(void*)*5, v_didChange_1586_);
v___x_1592_ = v_reuseFailAlloc_1595_;
goto v_reusejp_1591_;
}
v_reusejp_1591_:
{
lean_object* v___x_1593_; lean_object* v___x_1594_; 
v___x_1593_ = lean_st_ref_put(v_a_1461_, v___x_1592_);
v___x_1594_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1));
v___y_1540_ = v___x_1578_;
v___y_1541_ = v___y_1553_;
v_a_1542_ = v___x_1594_;
goto v___jp_1539_;
}
}
}
else
{
lean_object* v___x_1598_; 
lean_dec_ref(v_introduced_1481_);
lean_dec_ref(v_groundFacts_1479_);
lean_dec_ref(v_funInfo_1478_);
lean_dec_ref(v_predInfo_1477_);
lean_dec_ref(v_sortMap_1476_);
lean_dec_ref(v_sortInfo_1475_);
v___x_1598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1598_, 0, v___y_1579_);
v___y_1540_ = v___x_1578_;
v___y_1541_ = v___y_1553_;
v_a_1542_ = v___x_1598_;
goto v___jp_1539_;
}
}
}
}
}
else
{
lean_object* v___x_1604_; uint8_t v_tag_1605_; 
lean_del_object(v___x_1483_);
lean_dec_ref(v_introduced_1481_);
lean_dec_ref(v_quantifiedFacts_1480_);
lean_dec_ref(v_groundFacts_1479_);
lean_dec_ref(v_funInfo_1478_);
lean_dec_ref(v_predInfo_1477_);
lean_dec_ref(v_sortMap_1476_);
lean_dec_ref(v_sortInfo_1475_);
v___x_1604_ = lean_box(0);
v_tag_1605_ = 0;
struct lean_results_1 _res = {v___x_1604_, v_tag_1605_};
return _res;
}
v___jp_1485_:
{
lean_object* v___x_1488_; lean_object* v_caches_1489_; lean_object* v_typeAnalysis_1490_; lean_object* v_target_1491_; lean_object* v_hypotheses_1492_; uint8_t v_didChange_1493_; lean_object* v___x_1495_; uint8_t v_isShared_1496_; uint8_t v_isSharedCheck_1506_; 
v___x_1488_ = lean_st_ref_take(v___y_1487_);
v_caches_1489_ = lean_ctor_get(v___x_1488_, 0);
v_typeAnalysis_1490_ = lean_ctor_get(v___x_1488_, 1);
v_target_1491_ = lean_ctor_get(v___x_1488_, 2);
v_hypotheses_1492_ = lean_ctor_get(v___x_1488_, 3);
v_didChange_1493_ = lean_ctor_get_uint8(v___x_1488_, sizeof(void*)*5);
v_isSharedCheck_1506_ = !lean_is_exclusive(v___x_1488_);
if (v_isSharedCheck_1506_ == 0)
{
lean_object* v_unused_1507_; 
v_unused_1507_ = lean_ctor_get(v___x_1488_, 4);
lean_dec(v_unused_1507_);
v___x_1495_ = v___x_1488_;
v_isShared_1496_ = v_isSharedCheck_1506_;
goto v_resetjp_1494_;
}
else
{
lean_inc(v_hypotheses_1492_);
lean_inc(v_target_1491_);
lean_inc(v_typeAnalysis_1490_);
lean_inc(v_caches_1489_);
lean_dec(v___x_1488_);
v___x_1495_ = lean_box(0);
v_isShared_1496_ = v_isSharedCheck_1506_;
goto v_resetjp_1494_;
}
v_resetjp_1494_:
{
lean_object* v___x_1497_; lean_object* v___x_1499_; 
v___x_1497_ = lean_box(0);
if (v_isShared_1484_ == 0)
{
lean_ctor_set(v___x_1483_, 5, v_facts_1486_);
v___x_1499_ = v___x_1483_;
goto v_reusejp_1498_;
}
else
{
lean_object* v_reuseFailAlloc_1505_; 
v_reuseFailAlloc_1505_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_1505_, 0, v_sortInfo_1475_);
lean_ctor_set(v_reuseFailAlloc_1505_, 1, v_sortMap_1476_);
lean_ctor_set(v_reuseFailAlloc_1505_, 2, v_predInfo_1477_);
lean_ctor_set(v_reuseFailAlloc_1505_, 3, v_funInfo_1478_);
lean_ctor_set(v_reuseFailAlloc_1505_, 4, v_groundFacts_1479_);
lean_ctor_set(v_reuseFailAlloc_1505_, 5, v_facts_1486_);
lean_ctor_set(v_reuseFailAlloc_1505_, 6, v_introduced_1481_);
v___x_1499_ = v_reuseFailAlloc_1505_;
goto v_reusejp_1498_;
}
v_reusejp_1498_:
{
lean_object* v___x_1501_; 
if (v_isShared_1496_ == 0)
{
lean_ctor_set(v___x_1495_, 4, v___x_1499_);
v___x_1501_ = v___x_1495_;
goto v_reusejp_1500_;
}
else
{
lean_object* v_reuseFailAlloc_1504_; 
v_reuseFailAlloc_1504_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1504_, 0, v_caches_1489_);
lean_ctor_set(v_reuseFailAlloc_1504_, 1, v_typeAnalysis_1490_);
lean_ctor_set(v_reuseFailAlloc_1504_, 2, v_target_1491_);
lean_ctor_set(v_reuseFailAlloc_1504_, 3, v_hypotheses_1492_);
lean_ctor_set(v_reuseFailAlloc_1504_, 4, v___x_1499_);
lean_ctor_set_uint8(v_reuseFailAlloc_1504_, sizeof(void*)*5, v_didChange_1493_);
v___x_1501_ = v_reuseFailAlloc_1504_;
goto v_reusejp_1500_;
}
v_reusejp_1500_:
{
lean_object* v___x_1502_; uint8_t v_tag_1503_; 
v___x_1502_ = lean_st_ref_put(v___y_1487_, v___x_1501_);
v_tag_1503_ = 0;
struct lean_results_1 _res = {v___x_1497_, v_tag_1503_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___boxed(lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_){
_start:
{
lean_object* v_res_1619_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers(v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_, v_a_1615_, v_a_1616_, v_a_1617_);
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
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5(lean_object* v_00_u03b1_1620_, lean_object* v_x_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_x_1621_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1636_, lean_object* v_x_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_){
_start:
{
lean_object* v_res_1650_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5(v_00_u03b1_1636_, v_x_1637_, v___y_1638_, v___y_1639_, v___y_1640_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_);
v_res_1650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1650_, 0, _res.v0);
}
lean_dec(v___y_1648_);
lean_dec_ref(v___y_1647_);
lean_dec(v___y_1646_);
lean_dec_ref(v___y_1645_);
lean_dec(v___y_1644_);
lean_dec_ref(v___y_1643_);
lean_dec(v___y_1642_);
lean_dec_ref(v___y_1641_);
lean_dec(v___y_1640_);
lean_dec(v___y_1639_);
lean_dec_ref(v___y_1638_);
lean_dec_ref(v_x_1637_);
return v_res_1650_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4(lean_object* v_oldTraces_1651_, lean_object* v_data_1652_, lean_object* v_ref_1653_, lean_object* v_msg_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(v_oldTraces_1651_, v_data_1652_, v_ref_1653_, v_msg_1654_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___boxed(lean_object* v_oldTraces_1669_, lean_object* v_data_1670_, lean_object* v_ref_1671_, lean_object* v_msg_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_){
_start:
{
lean_object* v_res_1685_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4(v_oldTraces_1669_, v_data_1670_, v_ref_1671_, v_msg_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_);
v_res_1685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1685_, 0, _res.v0);
}
lean_dec(v___y_1683_);
lean_dec_ref(v___y_1682_);
lean_dec(v___y_1681_);
lean_dec_ref(v___y_1680_);
lean_dec(v___y_1679_);
lean_dec_ref(v___y_1678_);
lean_dec(v___y_1677_);
lean_dec_ref(v___y_1676_);
lean_dec(v___y_1675_);
lean_dec(v___y_1674_);
lean_dec_ref(v___y_1673_);
return v_res_1685_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1687_; lean_object* v___x_1688_; 
v___x_1687_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__0));
v___x_1688_ = l_Lean_stringToMessageData(v___x_1687_);
return v___x_1688_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0(lean_object* v_name_1689_, lean_object* v_x_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_){
_start:
{
lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; uint8_t v_tag_1706_; 
v___x_1703_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1);
v___x_1704_ = l_Lean_MessageData_ofName(v_name_1689_);
v___x_1705_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1705_, 0, v___x_1703_);
lean_ctor_set(v___x_1705_, 1, v___x_1704_);
v_tag_1706_ = 0;
struct lean_results_1 _res = {v___x_1705_, v_tag_1706_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed(lean_object* v_name_1707_, lean_object* v_x_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_){
_start:
{
lean_object* v_res_1721_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0(v_name_1707_, v_x_1708_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_);
v_res_1721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1721_, 0, _res.v0);
}
lean_dec(v___y_1719_);
lean_dec_ref(v___y_1718_);
lean_dec(v___y_1717_);
lean_dec_ref(v___y_1716_);
lean_dec(v___y_1715_);
lean_dec_ref(v___y_1714_);
lean_dec(v___y_1713_);
lean_dec_ref(v___y_1712_);
lean_dec(v___y_1711_);
lean_dec(v___y_1710_);
lean_dec_ref(v___y_1709_);
lean_dec_ref(v_x_1708_);
return v_res_1721_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0(lean_object* v_e_1722_){
_start:
{
if (lean_ptr_tag(v_e_1722_) == 0)
{
uint8_t v___x_1723_; 
v___x_1723_ = 2;
return v___x_1723_;
}
else
{
lean_object* v_a_1724_; uint8_t v___x_1725_; 
v_a_1724_ = lean_ctor_get(v_e_1722_, 0);
v___x_1725_ = lean_unbox(v_a_1724_);
if (v___x_1725_ == 0)
{
uint8_t v___x_1726_; 
v___x_1726_ = 1;
return v___x_1726_;
}
else
{
uint8_t v___x_1727_; 
v___x_1727_ = 0;
return v___x_1727_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0___boxed(lean_object* v_e_1728_){
_start:
{
uint8_t v_res_1729_; lean_object* v_r_1730_; 
v_res_1729_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0(v_e_1728_);
lean_dec_ref(v_e_1728_);
v_r_1730_ = lean_box(v_res_1729_);
return v_r_1730_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(lean_object* v_cls_1731_, uint8_t v_collapsed_1732_, lean_object* v_tag_1733_, lean_object* v_opts_1734_, uint8_t v_clsEnabled_1735_, lean_object* v_oldTraces_1736_, lean_object* v_msg_1737_, lean_object* v_resStartStop_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_){
_start:
{
lean_object* v_fst_1751_; lean_object* v_snd_1752_; lean_object* v___y_1754_; lean_object* v___y_1755_; lean_object* v_data_1756_; lean_object* v_fst_1762_; lean_object* v_snd_1763_; lean_object* v___x_1764_; uint8_t v___x_1765_; lean_object* v___y_1767_; lean_object* v_a_1768_; uint8_t v___y_1783_; double v___y_1816_; 
v_fst_1751_ = lean_ctor_get(v_resStartStop_1738_, 0);
lean_inc(v_fst_1751_);
v_snd_1752_ = lean_ctor_get(v_resStartStop_1738_, 1);
lean_inc(v_snd_1752_);
lean_dec_ref(v_resStartStop_1738_);
v_fst_1762_ = lean_ctor_get(v_snd_1752_, 0);
lean_inc(v_fst_1762_);
v_snd_1763_ = lean_ctor_get(v_snd_1752_, 1);
lean_inc(v_snd_1763_);
lean_dec(v_snd_1752_);
v___x_1764_ = l_Lean_trace_profiler;
v___x_1765_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1734_, v___x_1764_);
if (v___x_1765_ == 0)
{
v___y_1783_ = v___x_1765_;
goto v___jp_1782_;
}
else
{
lean_object* v___x_1821_; uint8_t v___x_1822_; 
v___x_1821_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1822_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1734_, v___x_1821_);
if (v___x_1822_ == 0)
{
lean_object* v___x_1823_; lean_object* v___x_1824_; double v___x_1825_; double v___x_1826_; double v___x_1827_; 
v___x_1823_ = l_Lean_trace_profiler_threshold;
v___x_1824_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1734_, v___x_1823_);
v___x_1825_ = lean_float_of_nat(v___x_1824_);
lean_dec(v___x_1824_);
v___x_1826_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1827_ = lean_float_div(v___x_1825_, v___x_1826_);
v___y_1816_ = v___x_1827_;
goto v___jp_1815_;
}
else
{
lean_object* v___x_1828_; lean_object* v___x_1829_; double v___x_1830_; 
v___x_1828_ = l_Lean_trace_profiler_threshold;
v___x_1829_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1734_, v___x_1828_);
v___x_1830_ = lean_float_of_nat(v___x_1829_);
lean_dec(v___x_1829_);
v___y_1816_ = v___x_1830_;
goto v___jp_1815_;
}
}
v___jp_1753_:
{
lean_object* v___y_1757_; uint8_t v___y_1758_; 
lean_inc(v___y_1755_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(v_oldTraces_1736_, v_data_1756_, v___y_1755_, v___y_1754_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v___y_1757_ = _res.v0;
v___y_1758_ = _res.v1;
}
if (v___y_1758_ == 0)
{
lean_object* v___y_1759_; uint8_t v___y_1760_; 
lean_dec(v___y_1757_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_fst_1751_);
v___y_1759_ = _res.v0;
v___y_1760_ = _res.v1;
}
lean_dec(v_fst_1751_);
struct lean_results_1 _res = {v___y_1759_, v___y_1760_};
return _res;
}
else
{
uint8_t v_tag_1761_; 
lean_dec(v_fst_1751_);
v_tag_1761_ = 1;
struct lean_results_1 _res = {v___y_1757_, v_tag_1761_};
return _res;
}
}
v___jp_1766_:
{
uint8_t v_result_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; double v___x_1772_; lean_object* v_data_1773_; 
v_result_1769_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0(v_fst_1751_);
v___x_1770_ = lean_box(v_result_1769_);
v___x_1771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1771_, 0, v___x_1770_);
v___x_1772_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1733_);
lean_inc_ref(v___x_1771_);
lean_inc(v_cls_1731_);
v_data_1773_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1773_, 0, v_cls_1731_);
lean_ctor_set(v_data_1773_, 1, v___x_1771_);
lean_ctor_set(v_data_1773_, 2, v_tag_1733_);
lean_ctor_set_float(v_data_1773_, sizeof(void*)*3, v___x_1772_);
lean_ctor_set_float(v_data_1773_, sizeof(void*)*3 + 8, v___x_1772_);
lean_ctor_set_uint8(v_data_1773_, sizeof(void*)*3 + 16, v_collapsed_1732_);
if (v___x_1765_ == 0)
{
lean_dec_ref_known(v___x_1771_, 1);
lean_dec(v_snd_1763_);
lean_dec(v_fst_1762_);
lean_dec_ref(v_tag_1733_);
lean_dec(v_cls_1731_);
v___y_1754_ = v_a_1768_;
v___y_1755_ = v___y_1767_;
v_data_1756_ = v_data_1773_;
goto v___jp_1753_;
}
else
{
lean_object* v_data_1774_; double v___x_1775_; double v___x_1776_; 
lean_dec_ref_known(v_data_1773_, 3);
v_data_1774_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1774_, 0, v_cls_1731_);
lean_ctor_set(v_data_1774_, 1, v___x_1771_);
lean_ctor_set(v_data_1774_, 2, v_tag_1733_);
v___x_1775_ = lean_unbox_float(v_fst_1762_);
lean_dec(v_fst_1762_);
lean_ctor_set_float(v_data_1774_, sizeof(void*)*3, v___x_1775_);
v___x_1776_ = lean_unbox_float(v_snd_1763_);
lean_dec(v_snd_1763_);
lean_ctor_set_float(v_data_1774_, sizeof(void*)*3 + 8, v___x_1776_);
lean_ctor_set_uint8(v_data_1774_, sizeof(void*)*3 + 16, v_collapsed_1732_);
v___y_1754_ = v_a_1768_;
v___y_1755_ = v___y_1767_;
v_data_1756_ = v_data_1774_;
goto v___jp_1753_;
}
}
v___jp_1777_:
{
lean_object* v_ref_1778_; lean_object* v___x_1779_; 
v_ref_1778_ = lean_ctor_get(v___y_1748_, 2);
lean_inc(v___y_1749_);
lean_inc_ref(v___y_1748_);
lean_inc(v___y_1747_);
lean_inc_ref(v___y_1746_);
lean_inc(v___y_1745_);
lean_inc_ref(v___y_1744_);
lean_inc(v___y_1743_);
lean_inc_ref(v___y_1742_);
lean_inc(v___y_1741_);
lean_inc(v___y_1740_);
lean_inc_ref(v___y_1739_);
lean_inc(v_fst_1751_);
v___x_1779_ = lean_apply_13(v_msg_1737_, v_fst_1751_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_, lean_box(0));
if (lean_ptr_tag(v___x_1779_) == 0)
{
lean_object* v_a_1780_; 
v_a_1780_ = lean_ctor_get(v___x_1779_, 0);
lean_inc(v_a_1780_);
lean_dec_ref_known(v___x_1779_, 1);
v___y_1767_ = v_ref_1778_;
v_a_1768_ = v_a_1780_;
goto v___jp_1766_;
}
else
{
lean_object* v___x_1781_; 
lean_dec_ref_known(v___x_1779_, 1);
v___x_1781_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1);
v___y_1767_ = v_ref_1778_;
v_a_1768_ = v___x_1781_;
goto v___jp_1766_;
}
}
v___jp_1782_:
{
if (v_clsEnabled_1735_ == 0)
{
if (v___y_1783_ == 0)
{
lean_object* v___x_1784_; lean_object* v_traceState_1785_; lean_object* v_env_1786_; lean_object* v_nextMacroScope_1787_; lean_object* v_ngen_1788_; lean_object* v_auxDeclNGen_1789_; lean_object* v_cache_1790_; lean_object* v_recordedDeps_1791_; lean_object* v_messages_1792_; lean_object* v_infoState_1793_; lean_object* v_snapshotTasks_1794_; lean_object* v___x_1796_; uint8_t v_isShared_1797_; uint8_t v_isSharedCheck_1814_; 
lean_dec(v_snd_1763_);
lean_dec(v_fst_1762_);
lean_dec_ref(v_msg_1737_);
lean_dec_ref(v_tag_1733_);
lean_dec(v_cls_1731_);
v___x_1784_ = lean_st_ref_take(v___y_1749_);
v_traceState_1785_ = lean_ctor_get(v___x_1784_, 4);
v_env_1786_ = lean_ctor_get(v___x_1784_, 0);
v_nextMacroScope_1787_ = lean_ctor_get(v___x_1784_, 1);
v_ngen_1788_ = lean_ctor_get(v___x_1784_, 2);
v_auxDeclNGen_1789_ = lean_ctor_get(v___x_1784_, 3);
v_cache_1790_ = lean_ctor_get(v___x_1784_, 5);
v_recordedDeps_1791_ = lean_ctor_get(v___x_1784_, 6);
v_messages_1792_ = lean_ctor_get(v___x_1784_, 7);
v_infoState_1793_ = lean_ctor_get(v___x_1784_, 8);
v_snapshotTasks_1794_ = lean_ctor_get(v___x_1784_, 9);
v_isSharedCheck_1814_ = !lean_is_exclusive(v___x_1784_);
if (v_isSharedCheck_1814_ == 0)
{
v___x_1796_ = v___x_1784_;
v_isShared_1797_ = v_isSharedCheck_1814_;
goto v_resetjp_1795_;
}
else
{
lean_inc(v_snapshotTasks_1794_);
lean_inc(v_infoState_1793_);
lean_inc(v_messages_1792_);
lean_inc(v_recordedDeps_1791_);
lean_inc(v_cache_1790_);
lean_inc(v_traceState_1785_);
lean_inc(v_auxDeclNGen_1789_);
lean_inc(v_ngen_1788_);
lean_inc(v_nextMacroScope_1787_);
lean_inc(v_env_1786_);
lean_dec(v___x_1784_);
v___x_1796_ = lean_box(0);
v_isShared_1797_ = v_isSharedCheck_1814_;
goto v_resetjp_1795_;
}
v_resetjp_1795_:
{
uint64_t v_tid_1798_; lean_object* v_traces_1799_; lean_object* v___x_1801_; uint8_t v_isShared_1802_; uint8_t v_isSharedCheck_1813_; 
v_tid_1798_ = lean_ctor_get_uint64(v_traceState_1785_, sizeof(void*)*1);
v_traces_1799_ = lean_ctor_get(v_traceState_1785_, 0);
v_isSharedCheck_1813_ = !lean_is_exclusive(v_traceState_1785_);
if (v_isSharedCheck_1813_ == 0)
{
v___x_1801_ = v_traceState_1785_;
v_isShared_1802_ = v_isSharedCheck_1813_;
goto v_resetjp_1800_;
}
else
{
lean_inc(v_traces_1799_);
lean_dec(v_traceState_1785_);
v___x_1801_ = lean_box(0);
v_isShared_1802_ = v_isSharedCheck_1813_;
goto v_resetjp_1800_;
}
v_resetjp_1800_:
{
lean_object* v___x_1803_; lean_object* v___x_1805_; 
v___x_1803_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1736_, v_traces_1799_);
lean_dec_ref(v_traces_1799_);
if (v_isShared_1802_ == 0)
{
lean_ctor_set(v___x_1801_, 0, v___x_1803_);
v___x_1805_ = v___x_1801_;
goto v_reusejp_1804_;
}
else
{
lean_object* v_reuseFailAlloc_1812_; 
v_reuseFailAlloc_1812_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1812_, 0, v___x_1803_);
lean_ctor_set_uint64(v_reuseFailAlloc_1812_, sizeof(void*)*1, v_tid_1798_);
v___x_1805_ = v_reuseFailAlloc_1812_;
goto v_reusejp_1804_;
}
v_reusejp_1804_:
{
lean_object* v___x_1807_; 
if (v_isShared_1797_ == 0)
{
lean_ctor_set(v___x_1796_, 4, v___x_1805_);
v___x_1807_ = v___x_1796_;
goto v_reusejp_1806_;
}
else
{
lean_object* v_reuseFailAlloc_1811_; 
v_reuseFailAlloc_1811_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1811_, 0, v_env_1786_);
lean_ctor_set(v_reuseFailAlloc_1811_, 1, v_nextMacroScope_1787_);
lean_ctor_set(v_reuseFailAlloc_1811_, 2, v_ngen_1788_);
lean_ctor_set(v_reuseFailAlloc_1811_, 3, v_auxDeclNGen_1789_);
lean_ctor_set(v_reuseFailAlloc_1811_, 4, v___x_1805_);
lean_ctor_set(v_reuseFailAlloc_1811_, 5, v_cache_1790_);
lean_ctor_set(v_reuseFailAlloc_1811_, 6, v_recordedDeps_1791_);
lean_ctor_set(v_reuseFailAlloc_1811_, 7, v_messages_1792_);
lean_ctor_set(v_reuseFailAlloc_1811_, 8, v_infoState_1793_);
lean_ctor_set(v_reuseFailAlloc_1811_, 9, v_snapshotTasks_1794_);
v___x_1807_ = v_reuseFailAlloc_1811_;
goto v_reusejp_1806_;
}
v_reusejp_1806_:
{
lean_object* v___x_1808_; lean_object* v___y_1809_; uint8_t v___y_1810_; 
v___x_1808_ = lean_st_ref_put(v___y_1749_, v___x_1807_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_fst_1751_);
v___y_1809_ = _res.v0;
v___y_1810_ = _res.v1;
}
lean_dec(v_fst_1751_);
struct lean_results_1 _res = {v___y_1809_, v___y_1810_};
return _res;
}
}
}
}
}
else
{
goto v___jp_1777_;
}
}
else
{
goto v___jp_1777_;
}
}
v___jp_1815_:
{
double v___x_1817_; double v___x_1818_; double v___x_1819_; uint8_t v___x_1820_; 
v___x_1817_ = lean_unbox_float(v_snd_1763_);
v___x_1818_ = lean_unbox_float(v_fst_1762_);
v___x_1819_ = lean_float_sub(v___x_1817_, v___x_1818_);
v___x_1820_ = lean_float_decLt(v___y_1816_, v___x_1819_);
v___y_1783_ = v___x_1820_;
goto v___jp_1782_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0___boxed(lean_object** _args){
lean_object* v_cls_1831_ = _args[0];
lean_object* v_collapsed_1832_ = _args[1];
lean_object* v_tag_1833_ = _args[2];
lean_object* v_opts_1834_ = _args[3];
lean_object* v_clsEnabled_1835_ = _args[4];
lean_object* v_oldTraces_1836_ = _args[5];
lean_object* v_msg_1837_ = _args[6];
lean_object* v_resStartStop_1838_ = _args[7];
lean_object* v___y_1839_ = _args[8];
lean_object* v___y_1840_ = _args[9];
lean_object* v___y_1841_ = _args[10];
lean_object* v___y_1842_ = _args[11];
lean_object* v___y_1843_ = _args[12];
lean_object* v___y_1844_ = _args[13];
lean_object* v___y_1845_ = _args[14];
lean_object* v___y_1846_ = _args[15];
lean_object* v___y_1847_ = _args[16];
lean_object* v___y_1848_ = _args[17];
lean_object* v___y_1849_ = _args[18];
lean_object* v___y_1850_ = _args[19];
_start:
{
uint8_t v_collapsed_boxed_1851_; uint8_t v_clsEnabled_boxed_1852_; lean_object* v_res_1853_; 
v_collapsed_boxed_1851_ = lean_unbox(v_collapsed_1832_);
v_clsEnabled_boxed_1852_ = lean_unbox(v_clsEnabled_1835_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v_cls_1831_, v_collapsed_boxed_1851_, v_tag_1833_, v_opts_1834_, v_clsEnabled_boxed_1852_, v_oldTraces_1836_, v_msg_1837_, v_resStartStop_1838_, v___y_1839_, v___y_1840_, v___y_1841_, v___y_1842_, v___y_1843_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_);
v_res_1853_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1853_, 0, _res.v0);
}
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
lean_dec_ref(v_opts_1834_);
return v_res_1853_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1(void){
_start:
{
lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; 
v___x_1858_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_1859_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__10));
v___x_1860_ = l_Lean_Name_append(v___x_1859_, v___x_1858_);
return v___x_1860_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3(void){
_start:
{
lean_object* v___x_1862_; lean_object* v___x_1863_; 
v___x_1862_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__2));
v___x_1863_ = l_Lean_stringToMessageData(v___x_1862_);
return v___x_1863_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline(lean_object* v_a_1864_, lean_object* v_a_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_){
_start:
{
uint8_t v___y_1877_; uint8_t v___y_1878_; lean_object* v___y_1879_; lean_object* v___y_1887_; lean_object* v___y_1888_; lean_object* v___y_1889_; lean_object* v___y_1890_; lean_object* v___y_1891_; lean_object* v___y_1892_; lean_object* v___y_1893_; lean_object* v___y_1894_; uint8_t v___y_1895_; lean_object* v___y_1896_; uint8_t v___y_1897_; lean_object* v___y_1898_; lean_object* v___y_1899_; lean_object* v___y_1900_; lean_object* v___y_1901_; uint8_t v___y_1902_; uint8_t v___y_1903_; lean_object* v___y_1904_; lean_object* v___y_1905_; lean_object* v___y_1906_; lean_object* v___y_1907_; lean_object* v_a_1908_; lean_object* v___y_1918_; lean_object* v___y_1919_; lean_object* v___y_1920_; lean_object* v___y_1921_; lean_object* v___y_1922_; lean_object* v___y_1923_; lean_object* v___y_1924_; uint8_t v___y_1925_; lean_object* v___y_1926_; uint8_t v___y_1927_; lean_object* v___y_1928_; lean_object* v___y_1929_; lean_object* v___y_1930_; lean_object* v___y_1931_; uint8_t v___y_1932_; uint8_t v___y_1933_; lean_object* v___y_1934_; lean_object* v___y_1935_; lean_object* v___y_1936_; lean_object* v___y_1937_; lean_object* v___y_1938_; lean_object* v_a_1939_; lean_object* v___y_1952_; lean_object* v___y_1953_; lean_object* v___y_1954_; lean_object* v___y_1955_; lean_object* v___y_1956_; lean_object* v___y_1957_; lean_object* v___y_1958_; uint8_t v___y_1959_; lean_object* v___y_1960_; lean_object* v___y_1961_; uint8_t v___y_1962_; lean_object* v___y_1963_; lean_object* v___y_1964_; lean_object* v___y_1965_; lean_object* v___y_1966_; uint8_t v___y_1967_; uint8_t v___y_1968_; lean_object* v___y_1969_; lean_object* v___y_1970_; lean_object* v___y_1971_; lean_object* v___y_2013_; uint8_t v___y_2014_; lean_object* v___y_2015_; lean_object* v___y_2016_; lean_object* v___y_2017_; lean_object* v___y_2018_; lean_object* v___y_2019_; lean_object* v___y_2020_; lean_object* v___y_2021_; lean_object* v___y_2022_; lean_object* v___y_2023_; lean_object* v___y_2024_; lean_object* v___y_2025_; lean_object* v___y_2056_; lean_object* v___y_2057_; lean_object* v___y_2058_; lean_object* v___y_2059_; lean_object* v___y_2060_; lean_object* v___y_2061_; lean_object* v___y_2062_; uint8_t v___y_2063_; lean_object* v___y_2064_; lean_object* v___y_2065_; lean_object* v___y_2066_; lean_object* v___y_2067_; lean_object* v___y_2068_; lean_object* v___y_2069_; lean_object* v___y_2075_; lean_object* v___y_2076_; lean_object* v___y_2077_; lean_object* v___y_2078_; lean_object* v___y_2079_; lean_object* v___y_2080_; lean_object* v___y_2081_; lean_object* v___y_2082_; lean_object* v___y_2083_; lean_object* v___y_2084_; uint8_t v___y_2085_; lean_object* v___y_2086_; lean_object* v___y_2087_; lean_object* v___y_2088_; lean_object* v___y_2089_; lean_object* v___y_2090_; lean_object* v___y_2091_; uint8_t v___y_2092_; lean_object* v___y_2093_; uint8_t v___y_2094_; lean_object* v___y_2095_; lean_object* v_a_2096_; lean_object* v___y_2106_; lean_object* v___y_2107_; lean_object* v___y_2108_; lean_object* v___y_2109_; lean_object* v___y_2110_; lean_object* v___y_2111_; lean_object* v___y_2112_; lean_object* v___y_2113_; lean_object* v___y_2114_; lean_object* v___y_2115_; uint8_t v___y_2116_; lean_object* v___y_2117_; lean_object* v___y_2118_; lean_object* v___y_2119_; lean_object* v___y_2120_; lean_object* v___y_2121_; lean_object* v___y_2122_; uint8_t v___y_2123_; lean_object* v___y_2124_; uint8_t v___y_2125_; lean_object* v___y_2126_; lean_object* v_a_2127_; lean_object* v___y_2140_; lean_object* v___y_2141_; lean_object* v___y_2142_; lean_object* v___y_2143_; lean_object* v___y_2144_; lean_object* v___y_2145_; lean_object* v___y_2146_; lean_object* v___y_2147_; lean_object* v___y_2148_; uint8_t v___y_2149_; lean_object* v___y_2150_; lean_object* v___y_2151_; lean_object* v___y_2152_; lean_object* v___y_2153_; lean_object* v___y_2154_; lean_object* v___y_2155_; uint8_t v___y_2156_; lean_object* v___y_2157_; uint8_t v___y_2158_; lean_object* v___y_2159_; lean_object* v___y_2201_; uint8_t v_fixedInt_2202_; uint8_t v___y_2203_; lean_object* v___y_2204_; lean_object* v___y_2205_; lean_object* v___y_2206_; lean_object* v___y_2207_; lean_object* v___y_2208_; lean_object* v___y_2209_; lean_object* v___y_2210_; lean_object* v___y_2211_; lean_object* v___y_2212_; lean_object* v___y_2213_; lean_object* v___y_2214_; lean_object* v___y_2233_; lean_object* v___y_2234_; lean_object* v___y_2235_; lean_object* v___y_2236_; lean_object* v___y_2237_; lean_object* v___y_2238_; uint8_t v___y_2239_; lean_object* v___y_2240_; lean_object* v___y_2241_; lean_object* v___y_2242_; lean_object* v___y_2243_; lean_object* v___y_2244_; lean_object* v___y_2245_; lean_object* v___y_2246_; lean_object* v___y_2253_; lean_object* v___y_2254_; lean_object* v___y_2255_; lean_object* v___y_2256_; lean_object* v___y_2257_; uint8_t v___y_2258_; lean_object* v___y_2259_; lean_object* v___y_2260_; lean_object* v___y_2261_; lean_object* v___y_2262_; lean_object* v___y_2263_; uint8_t v___y_2264_; lean_object* v___y_2265_; uint8_t v___y_2266_; lean_object* v___y_2267_; lean_object* v___y_2268_; lean_object* v___y_2269_; lean_object* v___y_2270_; lean_object* v___y_2271_; lean_object* v___y_2272_; lean_object* v___y_2273_; lean_object* v_a_2274_; lean_object* v___y_2284_; lean_object* v___y_2285_; lean_object* v___y_2286_; lean_object* v___y_2287_; lean_object* v___y_2288_; uint8_t v___y_2289_; lean_object* v___y_2290_; lean_object* v___y_2291_; lean_object* v___y_2292_; lean_object* v___y_2293_; lean_object* v___y_2294_; uint8_t v___y_2295_; lean_object* v___y_2296_; uint8_t v___y_2297_; lean_object* v___y_2298_; lean_object* v___y_2299_; lean_object* v___y_2300_; lean_object* v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v___y_2304_; lean_object* v_a_2305_; lean_object* v___y_2318_; lean_object* v___y_2319_; lean_object* v___y_2320_; lean_object* v___y_2321_; lean_object* v___y_2322_; uint8_t v___y_2323_; lean_object* v___y_2324_; lean_object* v___y_2325_; lean_object* v___y_2326_; lean_object* v___y_2327_; lean_object* v___y_2328_; uint8_t v___y_2329_; lean_object* v___y_2330_; lean_object* v___y_2331_; uint8_t v___y_2332_; lean_object* v___y_2333_; lean_object* v___y_2334_; lean_object* v___y_2335_; lean_object* v___y_2336_; lean_object* v___y_2337_; lean_object* v___y_2379_; uint8_t v_fixedInt_2380_; uint8_t v_enums_2381_; uint8_t v___y_2382_; lean_object* v___y_2383_; lean_object* v___y_2384_; lean_object* v___y_2385_; lean_object* v___y_2386_; lean_object* v___y_2387_; lean_object* v___y_2388_; lean_object* v___y_2389_; lean_object* v___y_2390_; lean_object* v___y_2391_; lean_object* v___y_2392_; lean_object* v___y_2393_; lean_object* v___y_2412_; lean_object* v___y_2413_; lean_object* v___y_2414_; lean_object* v___y_2415_; lean_object* v___y_2416_; lean_object* v___y_2417_; lean_object* v___y_2418_; lean_object* v___y_2419_; uint8_t v___y_2420_; lean_object* v___y_2421_; lean_object* v___y_2422_; lean_object* v___y_2423_; lean_object* v___y_2424_; lean_object* v___y_2425_; lean_object* v___y_2433_; lean_object* v___y_2434_; lean_object* v___y_2435_; lean_object* v___y_2436_; lean_object* v___y_2437_; lean_object* v___y_2438_; lean_object* v___y_2439_; lean_object* v___y_2440_; lean_object* v___y_2441_; uint8_t v___y_2442_; lean_object* v___y_2443_; lean_object* v___y_2444_; lean_object* v___y_2445_; lean_object* v___y_2446_; lean_object* v___y_2447_; lean_object* v___y_2448_; uint8_t v___y_2449_; uint8_t v___y_2450_; lean_object* v___y_2451_; lean_object* v___y_2452_; lean_object* v___y_2453_; lean_object* v_a_2454_; lean_object* v___y_2464_; lean_object* v___y_2465_; lean_object* v___y_2466_; lean_object* v___y_2467_; lean_object* v___y_2468_; lean_object* v___y_2469_; lean_object* v___y_2470_; lean_object* v___y_2471_; lean_object* v___y_2472_; uint8_t v___y_2473_; lean_object* v___y_2474_; lean_object* v___y_2475_; lean_object* v___y_2476_; lean_object* v___y_2477_; lean_object* v___y_2478_; uint8_t v___y_2479_; uint8_t v___y_2480_; lean_object* v___y_2481_; lean_object* v___y_2482_; lean_object* v___y_2483_; lean_object* v___y_2484_; lean_object* v_a_2485_; lean_object* v___y_2498_; lean_object* v___y_2499_; lean_object* v___y_2500_; lean_object* v___y_2501_; lean_object* v___y_2502_; lean_object* v___y_2503_; lean_object* v___y_2504_; lean_object* v___y_2505_; lean_object* v___y_2506_; uint8_t v___y_2507_; lean_object* v___y_2508_; lean_object* v___y_2509_; lean_object* v___y_2510_; uint8_t v___y_2511_; lean_object* v___y_2512_; lean_object* v___y_2513_; uint8_t v___y_2514_; lean_object* v___y_2515_; lean_object* v___y_2516_; lean_object* v___y_2517_; lean_object* v___y_2559_; uint8_t v_structures_2560_; uint8_t v_fixedInt_2561_; uint8_t v_enums_2562_; uint8_t v___y_2563_; lean_object* v___y_2564_; lean_object* v___y_2565_; lean_object* v___y_2566_; lean_object* v___y_2567_; lean_object* v___y_2568_; lean_object* v___y_2569_; lean_object* v___y_2570_; lean_object* v___y_2571_; lean_object* v___y_2572_; lean_object* v___y_2573_; lean_object* v___y_2574_; lean_object* v___y_2593_; lean_object* v___y_2594_; lean_object* v___y_2595_; lean_object* v___y_2596_; lean_object* v___y_2597_; lean_object* v___y_2598_; lean_object* v___y_2599_; uint8_t v___y_2600_; lean_object* v___y_2601_; lean_object* v___y_2602_; lean_object* v___y_2603_; lean_object* v___y_2604_; lean_object* v___y_2605_; lean_object* v___y_2606_; lean_object* v___y_2615_; lean_object* v___y_2616_; lean_object* v___y_2617_; lean_object* v___y_2618_; lean_object* v___y_2619_; lean_object* v___y_2620_; lean_object* v___y_2621_; lean_object* v___y_2622_; lean_object* v___y_2623_; uint8_t v___y_2624_; lean_object* v___y_2625_; lean_object* v___y_2626_; lean_object* v___y_2627_; uint8_t v___y_2628_; lean_object* v___y_2629_; lean_object* v___y_2630_; lean_object* v___y_2631_; uint8_t v___y_2632_; lean_object* v___y_2633_; lean_object* v___y_2634_; lean_object* v___y_2635_; lean_object* v_a_2636_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v___y_2651_; lean_object* v___y_2652_; lean_object* v___y_2653_; lean_object* v___y_2654_; lean_object* v___y_2655_; lean_object* v___y_2656_; lean_object* v___y_2657_; uint8_t v___y_2658_; lean_object* v___y_2659_; lean_object* v___y_2660_; lean_object* v___y_2661_; lean_object* v___y_2662_; uint8_t v___y_2663_; lean_object* v___y_2664_; lean_object* v___y_2665_; lean_object* v___y_2666_; uint8_t v___y_2667_; lean_object* v___y_2668_; lean_object* v___y_2669_; lean_object* v_a_2670_; lean_object* v___y_2680_; lean_object* v___y_2681_; lean_object* v___y_2682_; lean_object* v___y_2683_; lean_object* v___y_2684_; lean_object* v___y_2685_; lean_object* v___y_2686_; lean_object* v___y_2687_; lean_object* v___y_2688_; uint8_t v___y_2689_; lean_object* v___y_2690_; lean_object* v___y_2691_; lean_object* v___y_2692_; uint8_t v___y_2693_; lean_object* v___y_2694_; lean_object* v___y_2695_; uint8_t v___y_2696_; lean_object* v___y_2697_; lean_object* v___y_2698_; lean_object* v___y_2699_; lean_object* v___y_2741_; lean_object* v___y_2742_; lean_object* v___y_2743_; lean_object* v___y_2744_; lean_object* v___y_2745_; lean_object* v___y_2746_; lean_object* v___y_2747_; lean_object* v___y_2748_; lean_object* v___y_2749_; lean_object* v___y_2750_; lean_object* v___y_2751_; lean_object* v___y_2752_; lean_object* v___y_2753_; lean_object* v___y_2781_; lean_object* v___y_2782_; lean_object* v___y_2783_; lean_object* v___y_2784_; lean_object* v___y_2785_; lean_object* v___y_2786_; lean_object* v___y_2787_; uint8_t v___y_2788_; lean_object* v___y_2789_; lean_object* v___y_2790_; lean_object* v___y_2791_; lean_object* v___y_2792_; lean_object* v___y_2793_; lean_object* v___y_2794_; lean_object* v___y_2795_; lean_object* v___y_2796_; uint8_t v___y_2797_; lean_object* v___y_2798_; lean_object* v___y_2799_; lean_object* v___y_2800_; lean_object* v_a_2801_; lean_object* v___y_2811_; lean_object* v___y_2812_; lean_object* v___y_2813_; lean_object* v___y_2814_; lean_object* v___y_2815_; lean_object* v___y_2816_; lean_object* v___y_2817_; lean_object* v___y_2818_; uint8_t v___y_2819_; lean_object* v___y_2820_; lean_object* v___y_2821_; lean_object* v___y_2822_; lean_object* v___y_2823_; lean_object* v___y_2824_; lean_object* v___y_2825_; lean_object* v___y_2826_; uint8_t v___y_2827_; lean_object* v___y_2828_; lean_object* v___y_2829_; lean_object* v___y_2830_; lean_object* v_a_2831_; lean_object* v___y_2844_; lean_object* v___y_2845_; lean_object* v___y_2846_; lean_object* v___y_2847_; lean_object* v___y_2848_; lean_object* v___y_2849_; lean_object* v___y_2850_; lean_object* v___y_2851_; uint8_t v___y_2852_; lean_object* v___y_2853_; lean_object* v___y_2854_; lean_object* v___y_2855_; lean_object* v___y_2856_; lean_object* v___y_2857_; lean_object* v___y_2858_; uint8_t v___y_2859_; lean_object* v___y_2860_; lean_object* v___y_2861_; lean_object* v___y_2862_; lean_object* v___y_2904_; lean_object* v___y_2905_; lean_object* v___y_2906_; lean_object* v___y_2907_; lean_object* v___y_2908_; lean_object* v___y_2909_; lean_object* v___y_2910_; lean_object* v___y_2911_; lean_object* v___y_2912_; lean_object* v___y_2913_; lean_object* v___y_2914_; lean_object* v___y_2915_; lean_object* v___y_2934_; lean_object* v___y_2935_; lean_object* v___y_2936_; lean_object* v___y_2937_; lean_object* v___y_2938_; lean_object* v___y_2939_; lean_object* v___y_2940_; lean_object* v___y_2941_; lean_object* v___y_2942_; lean_object* v___y_2943_; lean_object* v___y_2944_; lean_object* v___y_2945_; uint8_t v___y_2946_; lean_object* v___y_2947_; lean_object* v___y_2953_; lean_object* v___y_2954_; lean_object* v___y_2955_; lean_object* v___y_2956_; lean_object* v___y_2957_; uint8_t v___y_2958_; lean_object* v___y_2959_; lean_object* v___y_2960_; lean_object* v___y_2961_; lean_object* v___y_2962_; lean_object* v___y_2963_; lean_object* v___y_2964_; lean_object* v___y_2965_; lean_object* v___y_2966_; lean_object* v___y_2967_; lean_object* v___y_2968_; lean_object* v___y_2969_; lean_object* v___y_2970_; uint8_t v___y_2971_; uint8_t v___y_2972_; lean_object* v___y_2973_; lean_object* v_a_2974_; lean_object* v___y_2984_; lean_object* v___y_2985_; lean_object* v___y_2986_; lean_object* v___y_2987_; lean_object* v___y_2988_; uint8_t v___y_2989_; lean_object* v___y_2990_; lean_object* v___y_2991_; lean_object* v___y_2992_; lean_object* v___y_2993_; lean_object* v___y_2994_; lean_object* v___y_2995_; lean_object* v___y_2996_; lean_object* v___y_2997_; lean_object* v___y_2998_; lean_object* v___y_2999_; lean_object* v___y_3000_; lean_object* v___y_3001_; lean_object* v___y_3002_; uint8_t v___y_3003_; uint8_t v___y_3004_; lean_object* v_a_3005_; lean_object* v___y_3018_; lean_object* v___y_3019_; lean_object* v___y_3020_; lean_object* v___y_3021_; lean_object* v___y_3022_; uint8_t v___y_3023_; lean_object* v___y_3024_; lean_object* v___y_3025_; lean_object* v___y_3026_; lean_object* v___y_3027_; lean_object* v___y_3028_; lean_object* v___y_3029_; lean_object* v___y_3030_; lean_object* v___y_3031_; lean_object* v___y_3032_; lean_object* v___y_3033_; uint8_t v___y_3034_; lean_object* v___y_3035_; lean_object* v___y_3036_; uint8_t v___y_3037_; lean_object* v___y_3079_; lean_object* v___y_3080_; lean_object* v___y_3081_; lean_object* v___y_3082_; lean_object* v___y_3083_; lean_object* v___y_3084_; lean_object* v___y_3085_; lean_object* v___y_3086_; lean_object* v___y_3087_; lean_object* v___y_3088_; lean_object* v___y_3089_; lean_object* v___y_3090_; lean_object* v___y_3109_; lean_object* v___y_3110_; lean_object* v___y_3111_; lean_object* v___y_3112_; lean_object* v___y_3113_; lean_object* v___y_3114_; lean_object* v___y_3115_; lean_object* v___y_3116_; lean_object* v___y_3117_; lean_object* v___y_3118_; lean_object* v___y_3119_; lean_object* v_toCold_3123_; lean_object* v_options_3124_; uint8_t v_hasTrace_3125_; 
v_toCold_3123_ = lean_ctor_get(v_a_1873_, 0);
v_options_3124_ = lean_ctor_get(v_toCold_3123_, 2);
v_hasTrace_3125_ = lean_ctor_get_uint8(v_options_3124_, sizeof(void*)*1);
if (v_hasTrace_3125_ == 0)
{
v___y_3109_ = v_a_1864_;
v___y_3110_ = v_a_1865_;
v___y_3111_ = v_a_1866_;
v___y_3112_ = v_a_1867_;
v___y_3113_ = v_a_1868_;
v___y_3114_ = v_a_1869_;
v___y_3115_ = v_a_1870_;
v___y_3116_ = v_a_1871_;
v___y_3117_ = v_a_1872_;
v___y_3118_ = v_a_1873_;
v___y_3119_ = v_a_1874_;
goto v___jp_3108_;
}
else
{
lean_object* v_inheritedTraceOptions_3126_; lean_object* v_cls_3127_; lean_object* v___x_3128_; uint8_t v___x_3129_; 
v_inheritedTraceOptions_3126_ = lean_ctor_get(v_toCold_3123_, 11);
v_cls_3127_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_3128_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_3129_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3126_, v_options_3124_, v___x_3128_);
if (v___x_3129_ == 0)
{
v___y_3109_ = v_a_1864_;
v___y_3110_ = v_a_1865_;
v___y_3111_ = v_a_1866_;
v___y_3112_ = v_a_1867_;
v___y_3113_ = v_a_1868_;
v___y_3114_ = v_a_1869_;
v___y_3115_ = v_a_1870_;
v___y_3116_ = v_a_1871_;
v___y_3117_ = v_a_1872_;
v___y_3118_ = v_a_1873_;
v___y_3119_ = v_a_1874_;
goto v___jp_3108_;
}
else
{
lean_object* v___x_3130_; lean_object* v___y_3131_; uint8_t v___y_3132_; 
v___x_3130_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(v_cls_3127_, v___x_3130_, v_a_1871_, v_a_1872_, v_a_1873_, v_a_1874_);
v___y_3131_ = _res.v0;
v___y_3132_ = _res.v1;
}
if (v___y_3132_ == 0)
{
lean_dec(v___y_3131_);
v___y_3109_ = v_a_1864_;
v___y_3110_ = v_a_1865_;
v___y_3111_ = v_a_1866_;
v___y_3112_ = v_a_1867_;
v___y_3113_ = v_a_1868_;
v___y_3114_ = v_a_1869_;
v___y_3115_ = v_a_1870_;
v___y_3116_ = v_a_1871_;
v___y_3117_ = v_a_1872_;
v___y_3118_ = v_a_1873_;
v___y_3119_ = v_a_1874_;
goto v___jp_3108_;
}
else
{
uint8_t v_tag_3133_; 
v_tag_3133_ = 1;
struct lean_results_1 _res = {v___y_3131_, v_tag_3133_};
return _res;
}
}
}
v___jp_1876_:
{
if (lean_ptr_tag(v___y_1879_) == 0)
{
lean_object* v_a_1880_; uint8_t v___x_1881_; 
v_a_1880_ = lean_ctor_get(v___y_1879_, 0);
lean_inc(v_a_1880_);
lean_dec_ref_known(v___y_1879_, 1);
v___x_1881_ = lean_unbox(v_a_1880_);
lean_dec(v_a_1880_);
if (v___x_1881_ == 0)
{
uint8_t v_tag_1882_; lean_object* v___x_1883_; 
v_tag_1882_ = 0;
v___x_1883_ = lean_box(v___y_1877_);
struct lean_results_1 _res = {v___x_1883_, v_tag_1882_};
return _res;
}
else
{
uint8_t v_tag_1884_; lean_object* v___x_1885_; 
v_tag_1884_ = 0;
v___x_1885_ = lean_box(v___y_1878_);
struct lean_results_1 _res = {v___x_1885_, v_tag_1884_};
return _res;
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1879_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1879_);
lean_dec_ref(v___y_1879_);
return _res;
}
}
v___jp_1886_:
{
lean_object* v___x_1909_; double v___x_1910_; double v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1909_ = lean_io_get_num_heartbeats();
v___x_1910_ = lean_float_of_nat(v___y_1893_);
lean_dec(v___y_1893_);
v___x_1911_ = lean_float_of_nat(v___x_1909_);
lean_dec(v___x_1909_);
v___x_1912_ = lean_box_float(v___x_1910_);
v___x_1913_ = lean_box_float(v___x_1911_);
v___x_1914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1914_, 0, v___x_1912_);
lean_ctor_set(v___x_1914_, 1, v___x_1913_);
v___x_1915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1915_, 0, v_a_1908_);
lean_ctor_set(v___x_1915_, 1, v___x_1914_);
lean_inc_ref(v___y_1901_);
lean_inc(v___y_1894_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_1894_, v___y_1903_, v___y_1901_, v___y_1904_, v___y_1895_, v___y_1906_, v___y_1890_, v___x_1915_, v___y_1892_, v___y_1898_, v___y_1907_, v___y_1891_, v___y_1887_, v___y_1905_, v___y_1900_, v___y_1899_, v___y_1889_, v___y_1888_, v___y_1896_);
v___x_1916_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1916_, 0, _res.v0);
}
v___y_1877_ = v___y_1902_;
v___y_1878_ = v___y_1897_;
v___y_1879_ = v___x_1916_;
goto v___jp_1876_;
}
v___jp_1917_:
{
lean_object* v___x_1940_; double v___x_1941_; double v___x_1942_; double v___x_1943_; double v___x_1944_; double v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; 
v___x_1940_ = lean_io_mono_nanos_now();
v___x_1941_ = lean_float_of_nat(v___y_1936_);
lean_dec(v___y_1936_);
v___x_1942_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1943_ = lean_float_div(v___x_1941_, v___x_1942_);
v___x_1944_ = lean_float_of_nat(v___x_1940_);
lean_dec(v___x_1940_);
v___x_1945_ = lean_float_div(v___x_1944_, v___x_1942_);
v___x_1946_ = lean_box_float(v___x_1943_);
v___x_1947_ = lean_box_float(v___x_1945_);
v___x_1948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1948_, 0, v___x_1946_);
lean_ctor_set(v___x_1948_, 1, v___x_1947_);
v___x_1949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1949_, 0, v_a_1939_);
lean_ctor_set(v___x_1949_, 1, v___x_1948_);
lean_inc_ref(v___y_1931_);
lean_inc(v___y_1924_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_1924_, v___y_1933_, v___y_1931_, v___y_1934_, v___y_1925_, v___y_1937_, v___y_1921_, v___x_1949_, v___y_1923_, v___y_1928_, v___y_1938_, v___y_1922_, v___y_1918_, v___y_1935_, v___y_1930_, v___y_1929_, v___y_1920_, v___y_1919_, v___y_1926_);
v___x_1950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1950_, 0, _res.v0);
}
v___y_1877_ = v___y_1932_;
v___y_1878_ = v___y_1927_;
v___y_1879_ = v___x_1950_;
goto v___jp_1876_;
}
v___jp_1951_:
{
lean_object* v___y_1972_; uint8_t v___y_1973_; lean_object* v___x_1974_; uint8_t v___x_1975_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_1961_);
v___y_1972_ = _res.v0;
v___y_1973_ = _res.v1;
}
v___x_1974_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1975_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_1969_, v___x_1974_);
if (v___x_1975_ == 0)
{
lean_object* v___x_1976_; lean_object* v___x_1977_; 
v___x_1976_ = lean_io_mono_nanos_now();
lean_inc(v___y_1961_);
lean_inc_ref(v___y_1953_);
lean_inc(v___y_1954_);
lean_inc_ref(v___y_1966_);
lean_inc(v___y_1965_);
lean_inc_ref(v___y_1970_);
lean_inc(v___y_1952_);
lean_inc_ref(v___y_1956_);
lean_inc(v___y_1971_);
lean_inc(v___y_1963_);
lean_inc_ref(v___y_1957_);
v___x_1977_ = lean_apply_12(v___y_1960_, v___y_1957_, v___y_1963_, v___y_1971_, v___y_1956_, v___y_1952_, v___y_1970_, v___y_1965_, v___y_1966_, v___y_1954_, v___y_1953_, v___y_1961_, lean_box(0));
if (lean_ptr_tag(v___x_1977_) == 0)
{
lean_object* v_a_1978_; lean_object* v___x_1980_; uint8_t v_isShared_1981_; uint8_t v_isSharedCheck_1985_; 
v_a_1978_ = lean_ctor_get(v___x_1977_, 0);
v_isSharedCheck_1985_ = !lean_is_exclusive(v___x_1977_);
if (v_isSharedCheck_1985_ == 0)
{
v___x_1980_ = v___x_1977_;
v_isShared_1981_ = v_isSharedCheck_1985_;
goto v_resetjp_1979_;
}
else
{
lean_inc(v_a_1978_);
lean_dec(v___x_1977_);
v___x_1980_ = lean_box(0);
v_isShared_1981_ = v_isSharedCheck_1985_;
goto v_resetjp_1979_;
}
v_resetjp_1979_:
{
lean_object* v___x_1983_; 
if (v_isShared_1981_ == 0)
{
lean_ctor_set_tag(v___x_1980_, 1);
v___x_1983_ = v___x_1980_;
goto v_reusejp_1982_;
}
else
{
lean_object* v_reuseFailAlloc_1984_; 
v_reuseFailAlloc_1984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1984_, 0, v_a_1978_);
v___x_1983_ = v_reuseFailAlloc_1984_;
goto v_reusejp_1982_;
}
v_reusejp_1982_:
{
v___y_1918_ = v___y_1952_;
v___y_1919_ = v___y_1953_;
v___y_1920_ = v___y_1954_;
v___y_1921_ = v___y_1955_;
v___y_1922_ = v___y_1956_;
v___y_1923_ = v___y_1957_;
v___y_1924_ = v___y_1958_;
v___y_1925_ = v___y_1959_;
v___y_1926_ = v___y_1961_;
v___y_1927_ = v___y_1962_;
v___y_1928_ = v___y_1963_;
v___y_1929_ = v___y_1966_;
v___y_1930_ = v___y_1965_;
v___y_1931_ = v___y_1964_;
v___y_1932_ = v___y_1967_;
v___y_1933_ = v___y_1968_;
v___y_1934_ = v___y_1969_;
v___y_1935_ = v___y_1970_;
v___y_1936_ = v___x_1976_;
v___y_1937_ = v___y_1972_;
v___y_1938_ = v___y_1971_;
v_a_1939_ = v___x_1983_;
goto v___jp_1917_;
}
}
}
else
{
lean_object* v_a_1986_; lean_object* v___x_1988_; uint8_t v_isShared_1989_; uint8_t v_isSharedCheck_1993_; 
v_a_1986_ = lean_ctor_get(v___x_1977_, 0);
v_isSharedCheck_1993_ = !lean_is_exclusive(v___x_1977_);
if (v_isSharedCheck_1993_ == 0)
{
v___x_1988_ = v___x_1977_;
v_isShared_1989_ = v_isSharedCheck_1993_;
goto v_resetjp_1987_;
}
else
{
lean_inc(v_a_1986_);
lean_dec(v___x_1977_);
v___x_1988_ = lean_box(0);
v_isShared_1989_ = v_isSharedCheck_1993_;
goto v_resetjp_1987_;
}
v_resetjp_1987_:
{
lean_object* v___x_1991_; 
if (v_isShared_1989_ == 0)
{
lean_ctor_set_tag(v___x_1988_, 0);
v___x_1991_ = v___x_1988_;
goto v_reusejp_1990_;
}
else
{
lean_object* v_reuseFailAlloc_1992_; 
v_reuseFailAlloc_1992_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1992_, 0, v_a_1986_);
v___x_1991_ = v_reuseFailAlloc_1992_;
goto v_reusejp_1990_;
}
v_reusejp_1990_:
{
v___y_1918_ = v___y_1952_;
v___y_1919_ = v___y_1953_;
v___y_1920_ = v___y_1954_;
v___y_1921_ = v___y_1955_;
v___y_1922_ = v___y_1956_;
v___y_1923_ = v___y_1957_;
v___y_1924_ = v___y_1958_;
v___y_1925_ = v___y_1959_;
v___y_1926_ = v___y_1961_;
v___y_1927_ = v___y_1962_;
v___y_1928_ = v___y_1963_;
v___y_1929_ = v___y_1966_;
v___y_1930_ = v___y_1965_;
v___y_1931_ = v___y_1964_;
v___y_1932_ = v___y_1967_;
v___y_1933_ = v___y_1968_;
v___y_1934_ = v___y_1969_;
v___y_1935_ = v___y_1970_;
v___y_1936_ = v___x_1976_;
v___y_1937_ = v___y_1972_;
v___y_1938_ = v___y_1971_;
v_a_1939_ = v___x_1991_;
goto v___jp_1917_;
}
}
}
}
else
{
lean_object* v___x_1994_; lean_object* v___x_1995_; 
v___x_1994_ = lean_io_get_num_heartbeats();
lean_inc(v___y_1961_);
lean_inc_ref(v___y_1953_);
lean_inc(v___y_1954_);
lean_inc_ref(v___y_1966_);
lean_inc(v___y_1965_);
lean_inc_ref(v___y_1970_);
lean_inc(v___y_1952_);
lean_inc_ref(v___y_1956_);
lean_inc(v___y_1971_);
lean_inc(v___y_1963_);
lean_inc_ref(v___y_1957_);
v___x_1995_ = lean_apply_12(v___y_1960_, v___y_1957_, v___y_1963_, v___y_1971_, v___y_1956_, v___y_1952_, v___y_1970_, v___y_1965_, v___y_1966_, v___y_1954_, v___y_1953_, v___y_1961_, lean_box(0));
if (lean_ptr_tag(v___x_1995_) == 0)
{
lean_object* v_a_1996_; lean_object* v___x_1998_; uint8_t v_isShared_1999_; uint8_t v_isSharedCheck_2003_; 
v_a_1996_ = lean_ctor_get(v___x_1995_, 0);
v_isSharedCheck_2003_ = !lean_is_exclusive(v___x_1995_);
if (v_isSharedCheck_2003_ == 0)
{
v___x_1998_ = v___x_1995_;
v_isShared_1999_ = v_isSharedCheck_2003_;
goto v_resetjp_1997_;
}
else
{
lean_inc(v_a_1996_);
lean_dec(v___x_1995_);
v___x_1998_ = lean_box(0);
v_isShared_1999_ = v_isSharedCheck_2003_;
goto v_resetjp_1997_;
}
v_resetjp_1997_:
{
lean_object* v___x_2001_; 
if (v_isShared_1999_ == 0)
{
lean_ctor_set_tag(v___x_1998_, 1);
v___x_2001_ = v___x_1998_;
goto v_reusejp_2000_;
}
else
{
lean_object* v_reuseFailAlloc_2002_; 
v_reuseFailAlloc_2002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2002_, 0, v_a_1996_);
v___x_2001_ = v_reuseFailAlloc_2002_;
goto v_reusejp_2000_;
}
v_reusejp_2000_:
{
v___y_1887_ = v___y_1952_;
v___y_1888_ = v___y_1953_;
v___y_1889_ = v___y_1954_;
v___y_1890_ = v___y_1955_;
v___y_1891_ = v___y_1956_;
v___y_1892_ = v___y_1957_;
v___y_1893_ = v___x_1994_;
v___y_1894_ = v___y_1958_;
v___y_1895_ = v___y_1959_;
v___y_1896_ = v___y_1961_;
v___y_1897_ = v___y_1962_;
v___y_1898_ = v___y_1963_;
v___y_1899_ = v___y_1966_;
v___y_1900_ = v___y_1965_;
v___y_1901_ = v___y_1964_;
v___y_1902_ = v___y_1967_;
v___y_1903_ = v___y_1968_;
v___y_1904_ = v___y_1969_;
v___y_1905_ = v___y_1970_;
v___y_1906_ = v___y_1972_;
v___y_1907_ = v___y_1971_;
v_a_1908_ = v___x_2001_;
goto v___jp_1886_;
}
}
}
else
{
lean_object* v_a_2004_; lean_object* v___x_2006_; uint8_t v_isShared_2007_; uint8_t v_isSharedCheck_2011_; 
v_a_2004_ = lean_ctor_get(v___x_1995_, 0);
v_isSharedCheck_2011_ = !lean_is_exclusive(v___x_1995_);
if (v_isSharedCheck_2011_ == 0)
{
v___x_2006_ = v___x_1995_;
v_isShared_2007_ = v_isSharedCheck_2011_;
goto v_resetjp_2005_;
}
else
{
lean_inc(v_a_2004_);
lean_dec(v___x_1995_);
v___x_2006_ = lean_box(0);
v_isShared_2007_ = v_isSharedCheck_2011_;
goto v_resetjp_2005_;
}
v_resetjp_2005_:
{
lean_object* v___x_2009_; 
if (v_isShared_2007_ == 0)
{
lean_ctor_set_tag(v___x_2006_, 0);
v___x_2009_ = v___x_2006_;
goto v_reusejp_2008_;
}
else
{
lean_object* v_reuseFailAlloc_2010_; 
v_reuseFailAlloc_2010_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2010_, 0, v_a_2004_);
v___x_2009_ = v_reuseFailAlloc_2010_;
goto v_reusejp_2008_;
}
v_reusejp_2008_:
{
v___y_1887_ = v___y_1952_;
v___y_1888_ = v___y_1953_;
v___y_1889_ = v___y_1954_;
v___y_1890_ = v___y_1955_;
v___y_1891_ = v___y_1956_;
v___y_1892_ = v___y_1957_;
v___y_1893_ = v___x_1994_;
v___y_1894_ = v___y_1958_;
v___y_1895_ = v___y_1959_;
v___y_1896_ = v___y_1961_;
v___y_1897_ = v___y_1962_;
v___y_1898_ = v___y_1963_;
v___y_1899_ = v___y_1966_;
v___y_1900_ = v___y_1965_;
v___y_1901_ = v___y_1964_;
v___y_1902_ = v___y_1967_;
v___y_1903_ = v___y_1968_;
v___y_1904_ = v___y_1969_;
v___y_1905_ = v___y_1970_;
v___y_1906_ = v___y_1972_;
v___y_1907_ = v___y_1971_;
v_a_1908_ = v___x_2009_;
goto v___jp_1886_;
}
}
}
}
}
v___jp_2012_:
{
lean_object* v___y_2026_; uint8_t v___y_2027_; lean_object* v___y_2028_; uint8_t v___y_2029_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg(v___y_2015_);
v___y_2026_ = _res.v0;
v___y_2027_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline(v___y_2026_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_, v___y_2025_);
v___y_2028_ = _res.v0;
v___y_2029_ = _res.v1;
}
lean_dec(v___y_2026_);
if (v___y_2029_ == 0)
{
uint8_t v___x_2030_; 
v___x_2030_ = lean_unbox(v___y_2028_);
if (v___x_2030_ == 0)
{
uint8_t v_shortCircuit_2031_; 
v_shortCircuit_2031_ = lean_ctor_get_uint8(v___y_2013_, sizeof(void*)*3 + 9);
if (v_shortCircuit_2031_ == 0)
{
struct lean_results_1 _res = {v___y_2028_, v___y_2029_};
return _res;
}
else
{
lean_object* v___x_2032_; lean_object* v_toCold_2033_; lean_object* v_options_2034_; uint8_t v_hasTrace_2035_; 
v___x_2032_ = l_Lean_Meta_Tactic_BVDecide_Normalize_shortCircuitPass;
v_toCold_2033_ = lean_ctor_get(v___y_2024_, 0);
v_options_2034_ = lean_ctor_get(v_toCold_2033_, 2);
v_hasTrace_2035_ = lean_ctor_get_uint8(v_options_2034_, sizeof(void*)*1);
if (v_hasTrace_2035_ == 0)
{
lean_object* v_run_x27_2036_; lean_object* v___x_2037_; uint8_t v___x_2038_; 
v_run_x27_2036_ = lean_ctor_get(v___x_2032_, 1);
lean_inc_ref(v_run_x27_2036_);
lean_inc(v___y_2025_);
lean_inc_ref(v___y_2024_);
lean_inc(v___y_2023_);
lean_inc_ref(v___y_2022_);
lean_inc(v___y_2021_);
lean_inc_ref(v___y_2020_);
lean_inc(v___y_2019_);
lean_inc_ref(v___y_2018_);
lean_inc(v___y_2017_);
lean_inc(v___y_2016_);
lean_inc_ref(v___y_2015_);
v___x_2037_ = lean_apply_12(v_run_x27_2036_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_, v___y_2025_, lean_box(0));
v___x_2038_ = lean_unbox(v___y_2028_);
lean_dec(v___y_2028_);
v___y_1877_ = v___x_2038_;
v___y_1878_ = v___y_2014_;
v___y_1879_ = v___x_2037_;
goto v___jp_1876_;
}
else
{
lean_object* v_name_2039_; lean_object* v_run_x27_2040_; lean_object* v_inheritedTraceOptions_2041_; lean_object* v___f_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; uint8_t v___x_2046_; 
v_name_2039_ = lean_ctor_get(v___x_2032_, 0);
v_run_x27_2040_ = lean_ctor_get(v___x_2032_, 1);
v_inheritedTraceOptions_2041_ = lean_ctor_get(v_toCold_2033_, 11);
lean_inc(v_name_2039_);
v___f_2042_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2042_, 0, v_name_2039_);
v___x_2043_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2044_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_2045_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2046_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2041_, v_options_2034_, v___x_2045_);
if (v___x_2046_ == 0)
{
lean_object* v___x_2047_; uint8_t v___x_2048_; 
v___x_2047_ = l_Lean_trace_profiler;
v___x_2048_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2034_, v___x_2047_);
if (v___x_2048_ == 0)
{
lean_object* v___x_2049_; uint8_t v___x_2050_; 
lean_dec_ref(v___f_2042_);
lean_inc_ref(v_run_x27_2040_);
lean_inc(v___y_2025_);
lean_inc_ref(v___y_2024_);
lean_inc(v___y_2023_);
lean_inc_ref(v___y_2022_);
lean_inc(v___y_2021_);
lean_inc_ref(v___y_2020_);
lean_inc(v___y_2019_);
lean_inc_ref(v___y_2018_);
lean_inc(v___y_2017_);
lean_inc(v___y_2016_);
lean_inc_ref(v___y_2015_);
v___x_2049_ = lean_apply_12(v_run_x27_2040_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_, v___y_2025_, lean_box(0));
v___x_2050_ = lean_unbox(v___y_2028_);
lean_dec(v___y_2028_);
v___y_1877_ = v___x_2050_;
v___y_1878_ = v___y_2014_;
v___y_1879_ = v___x_2049_;
goto v___jp_1876_;
}
else
{
uint8_t v___x_2051_; 
v___x_2051_ = lean_unbox(v___y_2028_);
lean_dec(v___y_2028_);
lean_inc_ref(v_run_x27_2040_);
v___y_1952_ = v___y_2019_;
v___y_1953_ = v___y_2024_;
v___y_1954_ = v___y_2023_;
v___y_1955_ = v___f_2042_;
v___y_1956_ = v___y_2018_;
v___y_1957_ = v___y_2015_;
v___y_1958_ = v___x_2043_;
v___y_1959_ = v___x_2046_;
v___y_1960_ = v_run_x27_2040_;
v___y_1961_ = v___y_2025_;
v___y_1962_ = v___y_2014_;
v___y_1963_ = v___y_2016_;
v___y_1964_ = v___x_2044_;
v___y_1965_ = v___y_2021_;
v___y_1966_ = v___y_2022_;
v___y_1967_ = v___x_2051_;
v___y_1968_ = v_hasTrace_2035_;
v___y_1969_ = v_options_2034_;
v___y_1970_ = v___y_2020_;
v___y_1971_ = v___y_2017_;
goto v___jp_1951_;
}
}
else
{
uint8_t v___x_2052_; 
v___x_2052_ = lean_unbox(v___y_2028_);
lean_dec(v___y_2028_);
lean_inc_ref(v_run_x27_2040_);
v___y_1952_ = v___y_2019_;
v___y_1953_ = v___y_2024_;
v___y_1954_ = v___y_2023_;
v___y_1955_ = v___f_2042_;
v___y_1956_ = v___y_2018_;
v___y_1957_ = v___y_2015_;
v___y_1958_ = v___x_2043_;
v___y_1959_ = v___x_2046_;
v___y_1960_ = v_run_x27_2040_;
v___y_1961_ = v___y_2025_;
v___y_1962_ = v___y_2014_;
v___y_1963_ = v___y_2016_;
v___y_1964_ = v___x_2044_;
v___y_1965_ = v___y_2021_;
v___y_1966_ = v___y_2022_;
v___y_1967_ = v___x_2052_;
v___y_1968_ = v_hasTrace_2035_;
v___y_1969_ = v_options_2034_;
v___y_1970_ = v___y_2020_;
v___y_1971_ = v___y_2017_;
goto v___jp_1951_;
}
}
}
}
else
{
uint8_t v_tag_2053_; lean_object* v___x_2054_; 
lean_dec(v___y_2028_);
v_tag_2053_ = 0;
v___x_2054_ = lean_box(v___y_2014_);
struct lean_results_1 _res = {v___x_2054_, v_tag_2053_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2028_, v___y_2029_};
return _res;
}
}
v___jp_2055_:
{
if (lean_ptr_tag(v___y_2069_) == 0)
{
lean_object* v_a_2070_; uint8_t v___x_2071_; 
v_a_2070_ = lean_ctor_get(v___y_2069_, 0);
lean_inc(v_a_2070_);
lean_dec_ref_known(v___y_2069_, 1);
v___x_2071_ = lean_unbox(v_a_2070_);
lean_dec(v_a_2070_);
if (v___x_2071_ == 0)
{
v___y_2013_ = v___y_2061_;
v___y_2014_ = v___y_2063_;
v___y_2015_ = v___y_2066_;
v___y_2016_ = v___y_2060_;
v___y_2017_ = v___y_2064_;
v___y_2018_ = v___y_2058_;
v___y_2019_ = v___y_2056_;
v___y_2020_ = v___y_2059_;
v___y_2021_ = v___y_2062_;
v___y_2022_ = v___y_2067_;
v___y_2023_ = v___y_2065_;
v___y_2024_ = v___y_2068_;
v___y_2025_ = v___y_2057_;
goto v___jp_2012_;
}
else
{
uint8_t v_tag_2072_; lean_object* v___x_2073_; 
v_tag_2072_ = 0;
v___x_2073_ = lean_box(v___y_2063_);
struct lean_results_1 _res = {v___x_2073_, v_tag_2072_};
return _res;
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2069_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2069_);
lean_dec_ref(v___y_2069_);
return _res;
}
}
v___jp_2074_:
{
lean_object* v___x_2097_; double v___x_2098_; double v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; 
v___x_2097_ = lean_io_get_num_heartbeats();
v___x_2098_ = lean_float_of_nat(v___y_2079_);
lean_dec(v___y_2079_);
v___x_2099_ = lean_float_of_nat(v___x_2097_);
lean_dec(v___x_2097_);
v___x_2100_ = lean_box_float(v___x_2098_);
v___x_2101_ = lean_box_float(v___x_2099_);
v___x_2102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2102_, 0, v___x_2100_);
lean_ctor_set(v___x_2102_, 1, v___x_2101_);
v___x_2103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2103_, 0, v_a_2096_);
lean_ctor_set(v___x_2103_, 1, v___x_2102_);
lean_inc_ref(v___y_2087_);
lean_inc(v___y_2090_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2090_, v___y_2094_, v___y_2087_, v___y_2078_, v___y_2092_, v___y_2081_, v___y_2083_, v___x_2103_, v___y_2093_, v___y_2082_, v___y_2089_, v___y_2077_, v___y_2075_, v___y_2080_, v___y_2086_, v___y_2091_, v___y_2088_, v___y_2095_, v___y_2076_);
v___x_2104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2104_, 0, _res.v0);
}
v___y_2056_ = v___y_2075_;
v___y_2057_ = v___y_2076_;
v___y_2058_ = v___y_2077_;
v___y_2059_ = v___y_2080_;
v___y_2060_ = v___y_2082_;
v___y_2061_ = v___y_2084_;
v___y_2062_ = v___y_2086_;
v___y_2063_ = v___y_2085_;
v___y_2064_ = v___y_2089_;
v___y_2065_ = v___y_2088_;
v___y_2066_ = v___y_2093_;
v___y_2067_ = v___y_2091_;
v___y_2068_ = v___y_2095_;
v___y_2069_ = v___x_2104_;
goto v___jp_2055_;
}
v___jp_2105_:
{
lean_object* v___x_2128_; double v___x_2129_; double v___x_2130_; double v___x_2131_; double v___x_2132_; double v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; 
v___x_2128_ = lean_io_mono_nanos_now();
v___x_2129_ = lean_float_of_nat(v___y_2110_);
lean_dec(v___y_2110_);
v___x_2130_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2131_ = lean_float_div(v___x_2129_, v___x_2130_);
v___x_2132_ = lean_float_of_nat(v___x_2128_);
lean_dec(v___x_2128_);
v___x_2133_ = lean_float_div(v___x_2132_, v___x_2130_);
v___x_2134_ = lean_box_float(v___x_2131_);
v___x_2135_ = lean_box_float(v___x_2133_);
v___x_2136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2136_, 0, v___x_2134_);
lean_ctor_set(v___x_2136_, 1, v___x_2135_);
v___x_2137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2137_, 0, v_a_2127_);
lean_ctor_set(v___x_2137_, 1, v___x_2136_);
lean_inc_ref(v___y_2118_);
lean_inc(v___y_2121_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2121_, v___y_2125_, v___y_2118_, v___y_2109_, v___y_2123_, v___y_2112_, v___y_2114_, v___x_2137_, v___y_2124_, v___y_2113_, v___y_2120_, v___y_2108_, v___y_2106_, v___y_2111_, v___y_2117_, v___y_2122_, v___y_2119_, v___y_2126_, v___y_2107_);
v___x_2138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2138_, 0, _res.v0);
}
v___y_2056_ = v___y_2106_;
v___y_2057_ = v___y_2107_;
v___y_2058_ = v___y_2108_;
v___y_2059_ = v___y_2111_;
v___y_2060_ = v___y_2113_;
v___y_2061_ = v___y_2115_;
v___y_2062_ = v___y_2117_;
v___y_2063_ = v___y_2116_;
v___y_2064_ = v___y_2120_;
v___y_2065_ = v___y_2119_;
v___y_2066_ = v___y_2124_;
v___y_2067_ = v___y_2122_;
v___y_2068_ = v___y_2126_;
v___y_2069_ = v___x_2138_;
goto v___jp_2055_;
}
v___jp_2139_:
{
lean_object* v___y_2160_; uint8_t v___y_2161_; lean_object* v___x_2162_; uint8_t v___x_2163_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2141_);
v___y_2160_ = _res.v0;
v___y_2161_ = _res.v1;
}
v___x_2162_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2163_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2143_, v___x_2162_);
if (v___x_2163_ == 0)
{
lean_object* v___x_2164_; lean_object* v___x_2165_; 
v___x_2164_ = lean_io_mono_nanos_now();
lean_inc(v___y_2141_);
lean_inc_ref(v___y_2159_);
lean_inc(v___y_2153_);
lean_inc_ref(v___y_2157_);
lean_inc(v___y_2150_);
lean_inc_ref(v___y_2145_);
lean_inc(v___y_2140_);
lean_inc_ref(v___y_2142_);
lean_inc(v___y_2152_);
lean_inc(v___y_2146_);
lean_inc_ref(v___y_2155_);
v___x_2165_ = lean_apply_12(v___y_2144_, v___y_2155_, v___y_2146_, v___y_2152_, v___y_2142_, v___y_2140_, v___y_2145_, v___y_2150_, v___y_2157_, v___y_2153_, v___y_2159_, v___y_2141_, lean_box(0));
if (lean_ptr_tag(v___x_2165_) == 0)
{
lean_object* v_a_2166_; lean_object* v___x_2168_; uint8_t v_isShared_2169_; uint8_t v_isSharedCheck_2173_; 
v_a_2166_ = lean_ctor_get(v___x_2165_, 0);
v_isSharedCheck_2173_ = !lean_is_exclusive(v___x_2165_);
if (v_isSharedCheck_2173_ == 0)
{
v___x_2168_ = v___x_2165_;
v_isShared_2169_ = v_isSharedCheck_2173_;
goto v_resetjp_2167_;
}
else
{
lean_inc(v_a_2166_);
lean_dec(v___x_2165_);
v___x_2168_ = lean_box(0);
v_isShared_2169_ = v_isSharedCheck_2173_;
goto v_resetjp_2167_;
}
v_resetjp_2167_:
{
lean_object* v___x_2171_; 
if (v_isShared_2169_ == 0)
{
lean_ctor_set_tag(v___x_2168_, 1);
v___x_2171_ = v___x_2168_;
goto v_reusejp_2170_;
}
else
{
lean_object* v_reuseFailAlloc_2172_; 
v_reuseFailAlloc_2172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2172_, 0, v_a_2166_);
v___x_2171_ = v_reuseFailAlloc_2172_;
goto v_reusejp_2170_;
}
v_reusejp_2170_:
{
v___y_2106_ = v___y_2140_;
v___y_2107_ = v___y_2141_;
v___y_2108_ = v___y_2142_;
v___y_2109_ = v___y_2143_;
v___y_2110_ = v___x_2164_;
v___y_2111_ = v___y_2145_;
v___y_2112_ = v___y_2160_;
v___y_2113_ = v___y_2146_;
v___y_2114_ = v___y_2147_;
v___y_2115_ = v___y_2148_;
v___y_2116_ = v___y_2149_;
v___y_2117_ = v___y_2150_;
v___y_2118_ = v___y_2151_;
v___y_2119_ = v___y_2153_;
v___y_2120_ = v___y_2152_;
v___y_2121_ = v___y_2154_;
v___y_2122_ = v___y_2157_;
v___y_2123_ = v___y_2156_;
v___y_2124_ = v___y_2155_;
v___y_2125_ = v___y_2158_;
v___y_2126_ = v___y_2159_;
v_a_2127_ = v___x_2171_;
goto v___jp_2105_;
}
}
}
else
{
lean_object* v_a_2174_; lean_object* v___x_2176_; uint8_t v_isShared_2177_; uint8_t v_isSharedCheck_2181_; 
v_a_2174_ = lean_ctor_get(v___x_2165_, 0);
v_isSharedCheck_2181_ = !lean_is_exclusive(v___x_2165_);
if (v_isSharedCheck_2181_ == 0)
{
v___x_2176_ = v___x_2165_;
v_isShared_2177_ = v_isSharedCheck_2181_;
goto v_resetjp_2175_;
}
else
{
lean_inc(v_a_2174_);
lean_dec(v___x_2165_);
v___x_2176_ = lean_box(0);
v_isShared_2177_ = v_isSharedCheck_2181_;
goto v_resetjp_2175_;
}
v_resetjp_2175_:
{
lean_object* v___x_2179_; 
if (v_isShared_2177_ == 0)
{
lean_ctor_set_tag(v___x_2176_, 0);
v___x_2179_ = v___x_2176_;
goto v_reusejp_2178_;
}
else
{
lean_object* v_reuseFailAlloc_2180_; 
v_reuseFailAlloc_2180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2180_, 0, v_a_2174_);
v___x_2179_ = v_reuseFailAlloc_2180_;
goto v_reusejp_2178_;
}
v_reusejp_2178_:
{
v___y_2106_ = v___y_2140_;
v___y_2107_ = v___y_2141_;
v___y_2108_ = v___y_2142_;
v___y_2109_ = v___y_2143_;
v___y_2110_ = v___x_2164_;
v___y_2111_ = v___y_2145_;
v___y_2112_ = v___y_2160_;
v___y_2113_ = v___y_2146_;
v___y_2114_ = v___y_2147_;
v___y_2115_ = v___y_2148_;
v___y_2116_ = v___y_2149_;
v___y_2117_ = v___y_2150_;
v___y_2118_ = v___y_2151_;
v___y_2119_ = v___y_2153_;
v___y_2120_ = v___y_2152_;
v___y_2121_ = v___y_2154_;
v___y_2122_ = v___y_2157_;
v___y_2123_ = v___y_2156_;
v___y_2124_ = v___y_2155_;
v___y_2125_ = v___y_2158_;
v___y_2126_ = v___y_2159_;
v_a_2127_ = v___x_2179_;
goto v___jp_2105_;
}
}
}
}
else
{
lean_object* v___x_2182_; lean_object* v___x_2183_; 
v___x_2182_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2141_);
lean_inc_ref(v___y_2159_);
lean_inc(v___y_2153_);
lean_inc_ref(v___y_2157_);
lean_inc(v___y_2150_);
lean_inc_ref(v___y_2145_);
lean_inc(v___y_2140_);
lean_inc_ref(v___y_2142_);
lean_inc(v___y_2152_);
lean_inc(v___y_2146_);
lean_inc_ref(v___y_2155_);
v___x_2183_ = lean_apply_12(v___y_2144_, v___y_2155_, v___y_2146_, v___y_2152_, v___y_2142_, v___y_2140_, v___y_2145_, v___y_2150_, v___y_2157_, v___y_2153_, v___y_2159_, v___y_2141_, lean_box(0));
if (lean_ptr_tag(v___x_2183_) == 0)
{
lean_object* v_a_2184_; lean_object* v___x_2186_; uint8_t v_isShared_2187_; uint8_t v_isSharedCheck_2191_; 
v_a_2184_ = lean_ctor_get(v___x_2183_, 0);
v_isSharedCheck_2191_ = !lean_is_exclusive(v___x_2183_);
if (v_isSharedCheck_2191_ == 0)
{
v___x_2186_ = v___x_2183_;
v_isShared_2187_ = v_isSharedCheck_2191_;
goto v_resetjp_2185_;
}
else
{
lean_inc(v_a_2184_);
lean_dec(v___x_2183_);
v___x_2186_ = lean_box(0);
v_isShared_2187_ = v_isSharedCheck_2191_;
goto v_resetjp_2185_;
}
v_resetjp_2185_:
{
lean_object* v___x_2189_; 
if (v_isShared_2187_ == 0)
{
lean_ctor_set_tag(v___x_2186_, 1);
v___x_2189_ = v___x_2186_;
goto v_reusejp_2188_;
}
else
{
lean_object* v_reuseFailAlloc_2190_; 
v_reuseFailAlloc_2190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2190_, 0, v_a_2184_);
v___x_2189_ = v_reuseFailAlloc_2190_;
goto v_reusejp_2188_;
}
v_reusejp_2188_:
{
v___y_2075_ = v___y_2140_;
v___y_2076_ = v___y_2141_;
v___y_2077_ = v___y_2142_;
v___y_2078_ = v___y_2143_;
v___y_2079_ = v___x_2182_;
v___y_2080_ = v___y_2145_;
v___y_2081_ = v___y_2160_;
v___y_2082_ = v___y_2146_;
v___y_2083_ = v___y_2147_;
v___y_2084_ = v___y_2148_;
v___y_2085_ = v___y_2149_;
v___y_2086_ = v___y_2150_;
v___y_2087_ = v___y_2151_;
v___y_2088_ = v___y_2153_;
v___y_2089_ = v___y_2152_;
v___y_2090_ = v___y_2154_;
v___y_2091_ = v___y_2157_;
v___y_2092_ = v___y_2156_;
v___y_2093_ = v___y_2155_;
v___y_2094_ = v___y_2158_;
v___y_2095_ = v___y_2159_;
v_a_2096_ = v___x_2189_;
goto v___jp_2074_;
}
}
}
else
{
lean_object* v_a_2192_; lean_object* v___x_2194_; uint8_t v_isShared_2195_; uint8_t v_isSharedCheck_2199_; 
v_a_2192_ = lean_ctor_get(v___x_2183_, 0);
v_isSharedCheck_2199_ = !lean_is_exclusive(v___x_2183_);
if (v_isSharedCheck_2199_ == 0)
{
v___x_2194_ = v___x_2183_;
v_isShared_2195_ = v_isSharedCheck_2199_;
goto v_resetjp_2193_;
}
else
{
lean_inc(v_a_2192_);
lean_dec(v___x_2183_);
v___x_2194_ = lean_box(0);
v_isShared_2195_ = v_isSharedCheck_2199_;
goto v_resetjp_2193_;
}
v_resetjp_2193_:
{
lean_object* v___x_2197_; 
if (v_isShared_2195_ == 0)
{
lean_ctor_set_tag(v___x_2194_, 0);
v___x_2197_ = v___x_2194_;
goto v_reusejp_2196_;
}
else
{
lean_object* v_reuseFailAlloc_2198_; 
v_reuseFailAlloc_2198_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2198_, 0, v_a_2192_);
v___x_2197_ = v_reuseFailAlloc_2198_;
goto v_reusejp_2196_;
}
v_reusejp_2196_:
{
v___y_2075_ = v___y_2140_;
v___y_2076_ = v___y_2141_;
v___y_2077_ = v___y_2142_;
v___y_2078_ = v___y_2143_;
v___y_2079_ = v___x_2182_;
v___y_2080_ = v___y_2145_;
v___y_2081_ = v___y_2160_;
v___y_2082_ = v___y_2146_;
v___y_2083_ = v___y_2147_;
v___y_2084_ = v___y_2148_;
v___y_2085_ = v___y_2149_;
v___y_2086_ = v___y_2150_;
v___y_2087_ = v___y_2151_;
v___y_2088_ = v___y_2153_;
v___y_2089_ = v___y_2152_;
v___y_2090_ = v___y_2154_;
v___y_2091_ = v___y_2157_;
v___y_2092_ = v___y_2156_;
v___y_2093_ = v___y_2155_;
v___y_2094_ = v___y_2158_;
v___y_2095_ = v___y_2159_;
v_a_2096_ = v___x_2197_;
goto v___jp_2074_;
}
}
}
}
}
v___jp_2200_:
{
if (v_fixedInt_2202_ == 0)
{
v___y_2013_ = v___y_2201_;
v___y_2014_ = v___y_2203_;
v___y_2015_ = v___y_2204_;
v___y_2016_ = v___y_2205_;
v___y_2017_ = v___y_2206_;
v___y_2018_ = v___y_2207_;
v___y_2019_ = v___y_2208_;
v___y_2020_ = v___y_2209_;
v___y_2021_ = v___y_2210_;
v___y_2022_ = v___y_2211_;
v___y_2023_ = v___y_2212_;
v___y_2024_ = v___y_2213_;
v___y_2025_ = v___y_2214_;
goto v___jp_2012_;
}
else
{
lean_object* v___x_2215_; lean_object* v_toCold_2216_; lean_object* v_options_2217_; uint8_t v_hasTrace_2218_; 
v___x_2215_ = l_Lean_Meta_Tactic_BVDecide_Normalize_intToBitVecPass;
v_toCold_2216_ = lean_ctor_get(v___y_2213_, 0);
v_options_2217_ = lean_ctor_get(v_toCold_2216_, 2);
v_hasTrace_2218_ = lean_ctor_get_uint8(v_options_2217_, sizeof(void*)*1);
if (v_hasTrace_2218_ == 0)
{
lean_object* v_run_x27_2219_; lean_object* v___x_2220_; 
v_run_x27_2219_ = lean_ctor_get(v___x_2215_, 1);
lean_inc_ref(v_run_x27_2219_);
lean_inc(v___y_2214_);
lean_inc_ref(v___y_2213_);
lean_inc(v___y_2212_);
lean_inc_ref(v___y_2211_);
lean_inc(v___y_2210_);
lean_inc_ref(v___y_2209_);
lean_inc(v___y_2208_);
lean_inc_ref(v___y_2207_);
lean_inc(v___y_2206_);
lean_inc(v___y_2205_);
lean_inc_ref(v___y_2204_);
v___x_2220_ = lean_apply_12(v_run_x27_2219_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_, v___y_2212_, v___y_2213_, v___y_2214_, lean_box(0));
v___y_2056_ = v___y_2208_;
v___y_2057_ = v___y_2214_;
v___y_2058_ = v___y_2207_;
v___y_2059_ = v___y_2209_;
v___y_2060_ = v___y_2205_;
v___y_2061_ = v___y_2201_;
v___y_2062_ = v___y_2210_;
v___y_2063_ = v___y_2203_;
v___y_2064_ = v___y_2206_;
v___y_2065_ = v___y_2212_;
v___y_2066_ = v___y_2204_;
v___y_2067_ = v___y_2211_;
v___y_2068_ = v___y_2213_;
v___y_2069_ = v___x_2220_;
goto v___jp_2055_;
}
else
{
lean_object* v_name_2221_; lean_object* v_run_x27_2222_; lean_object* v_inheritedTraceOptions_2223_; lean_object* v___f_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; uint8_t v___x_2228_; 
v_name_2221_ = lean_ctor_get(v___x_2215_, 0);
v_run_x27_2222_ = lean_ctor_get(v___x_2215_, 1);
v_inheritedTraceOptions_2223_ = lean_ctor_get(v_toCold_2216_, 11);
lean_inc(v_name_2221_);
v___f_2224_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2224_, 0, v_name_2221_);
v___x_2225_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2226_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_2227_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2228_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2223_, v_options_2217_, v___x_2227_);
if (v___x_2228_ == 0)
{
lean_object* v___x_2229_; uint8_t v___x_2230_; 
v___x_2229_ = l_Lean_trace_profiler;
v___x_2230_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2217_, v___x_2229_);
if (v___x_2230_ == 0)
{
lean_object* v___x_2231_; 
lean_dec_ref(v___f_2224_);
lean_inc_ref(v_run_x27_2222_);
lean_inc(v___y_2214_);
lean_inc_ref(v___y_2213_);
lean_inc(v___y_2212_);
lean_inc_ref(v___y_2211_);
lean_inc(v___y_2210_);
lean_inc_ref(v___y_2209_);
lean_inc(v___y_2208_);
lean_inc_ref(v___y_2207_);
lean_inc(v___y_2206_);
lean_inc(v___y_2205_);
lean_inc_ref(v___y_2204_);
v___x_2231_ = lean_apply_12(v_run_x27_2222_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_, v___y_2212_, v___y_2213_, v___y_2214_, lean_box(0));
v___y_2056_ = v___y_2208_;
v___y_2057_ = v___y_2214_;
v___y_2058_ = v___y_2207_;
v___y_2059_ = v___y_2209_;
v___y_2060_ = v___y_2205_;
v___y_2061_ = v___y_2201_;
v___y_2062_ = v___y_2210_;
v___y_2063_ = v___y_2203_;
v___y_2064_ = v___y_2206_;
v___y_2065_ = v___y_2212_;
v___y_2066_ = v___y_2204_;
v___y_2067_ = v___y_2211_;
v___y_2068_ = v___y_2213_;
v___y_2069_ = v___x_2231_;
goto v___jp_2055_;
}
else
{
lean_inc_ref(v_run_x27_2222_);
v___y_2140_ = v___y_2208_;
v___y_2141_ = v___y_2214_;
v___y_2142_ = v___y_2207_;
v___y_2143_ = v_options_2217_;
v___y_2144_ = v_run_x27_2222_;
v___y_2145_ = v___y_2209_;
v___y_2146_ = v___y_2205_;
v___y_2147_ = v___f_2224_;
v___y_2148_ = v___y_2201_;
v___y_2149_ = v___y_2203_;
v___y_2150_ = v___y_2210_;
v___y_2151_ = v___x_2226_;
v___y_2152_ = v___y_2206_;
v___y_2153_ = v___y_2212_;
v___y_2154_ = v___x_2225_;
v___y_2155_ = v___y_2204_;
v___y_2156_ = v___x_2228_;
v___y_2157_ = v___y_2211_;
v___y_2158_ = v_hasTrace_2218_;
v___y_2159_ = v___y_2213_;
goto v___jp_2139_;
}
}
else
{
lean_inc_ref(v_run_x27_2222_);
v___y_2140_ = v___y_2208_;
v___y_2141_ = v___y_2214_;
v___y_2142_ = v___y_2207_;
v___y_2143_ = v_options_2217_;
v___y_2144_ = v_run_x27_2222_;
v___y_2145_ = v___y_2209_;
v___y_2146_ = v___y_2205_;
v___y_2147_ = v___f_2224_;
v___y_2148_ = v___y_2201_;
v___y_2149_ = v___y_2203_;
v___y_2150_ = v___y_2210_;
v___y_2151_ = v___x_2226_;
v___y_2152_ = v___y_2206_;
v___y_2153_ = v___y_2212_;
v___y_2154_ = v___x_2225_;
v___y_2155_ = v___y_2204_;
v___y_2156_ = v___x_2228_;
v___y_2157_ = v___y_2211_;
v___y_2158_ = v_hasTrace_2218_;
v___y_2159_ = v___y_2213_;
goto v___jp_2139_;
}
}
}
}
v___jp_2232_:
{
if (lean_ptr_tag(v___y_2246_) == 0)
{
lean_object* v_a_2247_; uint8_t v___x_2248_; 
v_a_2247_ = lean_ctor_get(v___y_2246_, 0);
lean_inc(v_a_2247_);
lean_dec_ref_known(v___y_2246_, 1);
v___x_2248_ = lean_unbox(v_a_2247_);
lean_dec(v_a_2247_);
if (v___x_2248_ == 0)
{
uint8_t v_fixedInt_2249_; 
v_fixedInt_2249_ = lean_ctor_get_uint8(v___y_2238_, sizeof(void*)*3 + 6);
v___y_2201_ = v___y_2238_;
v_fixedInt_2202_ = v_fixedInt_2249_;
v___y_2203_ = v___y_2239_;
v___y_2204_ = v___y_2236_;
v___y_2205_ = v___y_2233_;
v___y_2206_ = v___y_2235_;
v___y_2207_ = v___y_2243_;
v___y_2208_ = v___y_2241_;
v___y_2209_ = v___y_2237_;
v___y_2210_ = v___y_2244_;
v___y_2211_ = v___y_2234_;
v___y_2212_ = v___y_2245_;
v___y_2213_ = v___y_2240_;
v___y_2214_ = v___y_2242_;
goto v___jp_2200_;
}
else
{
uint8_t v_tag_2250_; lean_object* v___x_2251_; 
v_tag_2250_ = 0;
v___x_2251_ = lean_box(v___y_2239_);
struct lean_results_1 _res = {v___x_2251_, v_tag_2250_};
return _res;
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2246_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2246_);
lean_dec_ref(v___y_2246_);
return _res;
}
}
v___jp_2252_:
{
lean_object* v___x_2275_; double v___x_2276_; double v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; 
v___x_2275_ = lean_io_get_num_heartbeats();
v___x_2276_ = lean_float_of_nat(v___y_2256_);
lean_dec(v___y_2256_);
v___x_2277_ = lean_float_of_nat(v___x_2275_);
lean_dec(v___x_2275_);
v___x_2278_ = lean_box_float(v___x_2276_);
v___x_2279_ = lean_box_float(v___x_2277_);
v___x_2280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2280_, 0, v___x_2278_);
lean_ctor_set(v___x_2280_, 1, v___x_2279_);
v___x_2281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2281_, 0, v_a_2274_);
lean_ctor_set(v___x_2281_, 1, v___x_2280_);
lean_inc_ref(v___y_2270_);
lean_inc(v___y_2254_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2254_, v___y_2266_, v___y_2270_, v___y_2263_, v___y_2258_, v___y_2269_, v___y_2257_, v___x_2281_, v___y_2260_, v___y_2253_, v___y_2259_, v___y_2271_, v___y_2267_, v___y_2261_, v___y_2273_, v___y_2255_, v___y_2272_, v___y_2265_, v___y_2268_);
v___x_2282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2282_, 0, _res.v0);
}
v___y_2233_ = v___y_2253_;
v___y_2234_ = v___y_2255_;
v___y_2235_ = v___y_2259_;
v___y_2236_ = v___y_2260_;
v___y_2237_ = v___y_2261_;
v___y_2238_ = v___y_2262_;
v___y_2239_ = v___y_2264_;
v___y_2240_ = v___y_2265_;
v___y_2241_ = v___y_2267_;
v___y_2242_ = v___y_2268_;
v___y_2243_ = v___y_2271_;
v___y_2244_ = v___y_2273_;
v___y_2245_ = v___y_2272_;
v___y_2246_ = v___x_2282_;
goto v___jp_2232_;
}
v___jp_2283_:
{
lean_object* v___x_2306_; double v___x_2307_; double v___x_2308_; double v___x_2309_; double v___x_2310_; double v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; 
v___x_2306_ = lean_io_mono_nanos_now();
v___x_2307_ = lean_float_of_nat(v___y_2287_);
lean_dec(v___y_2287_);
v___x_2308_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2309_ = lean_float_div(v___x_2307_, v___x_2308_);
v___x_2310_ = lean_float_of_nat(v___x_2306_);
lean_dec(v___x_2306_);
v___x_2311_ = lean_float_div(v___x_2310_, v___x_2308_);
v___x_2312_ = lean_box_float(v___x_2309_);
v___x_2313_ = lean_box_float(v___x_2311_);
v___x_2314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2314_, 0, v___x_2312_);
lean_ctor_set(v___x_2314_, 1, v___x_2313_);
v___x_2315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2315_, 0, v_a_2305_);
lean_ctor_set(v___x_2315_, 1, v___x_2314_);
lean_inc_ref(v___y_2301_);
lean_inc(v___y_2285_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2285_, v___y_2297_, v___y_2301_, v___y_2294_, v___y_2289_, v___y_2300_, v___y_2288_, v___x_2315_, v___y_2291_, v___y_2284_, v___y_2290_, v___y_2302_, v___y_2298_, v___y_2292_, v___y_2304_, v___y_2286_, v___y_2303_, v___y_2296_, v___y_2299_);
v___x_2316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2316_, 0, _res.v0);
}
v___y_2233_ = v___y_2284_;
v___y_2234_ = v___y_2286_;
v___y_2235_ = v___y_2290_;
v___y_2236_ = v___y_2291_;
v___y_2237_ = v___y_2292_;
v___y_2238_ = v___y_2293_;
v___y_2239_ = v___y_2295_;
v___y_2240_ = v___y_2296_;
v___y_2241_ = v___y_2298_;
v___y_2242_ = v___y_2299_;
v___y_2243_ = v___y_2302_;
v___y_2244_ = v___y_2304_;
v___y_2245_ = v___y_2303_;
v___y_2246_ = v___x_2316_;
goto v___jp_2232_;
}
v___jp_2317_:
{
lean_object* v___y_2338_; uint8_t v___y_2339_; lean_object* v___x_2340_; uint8_t v___x_2341_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2333_);
v___y_2338_ = _res.v0;
v___y_2339_ = _res.v1;
}
v___x_2340_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2341_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2327_, v___x_2340_);
if (v___x_2341_ == 0)
{
lean_object* v___x_2342_; lean_object* v___x_2343_; 
v___x_2342_ = lean_io_mono_nanos_now();
lean_inc(v___y_2333_);
lean_inc_ref(v___y_2330_);
lean_inc(v___y_2337_);
lean_inc_ref(v___y_2321_);
lean_inc(v___y_2336_);
lean_inc_ref(v___y_2326_);
lean_inc(v___y_2331_);
lean_inc_ref(v___y_2334_);
lean_inc(v___y_2324_);
lean_inc(v___y_2318_);
lean_inc_ref(v___y_2325_);
v___x_2343_ = lean_apply_12(v___y_2319_, v___y_2325_, v___y_2318_, v___y_2324_, v___y_2334_, v___y_2331_, v___y_2326_, v___y_2336_, v___y_2321_, v___y_2337_, v___y_2330_, v___y_2333_, lean_box(0));
if (lean_ptr_tag(v___x_2343_) == 0)
{
lean_object* v_a_2344_; lean_object* v___x_2346_; uint8_t v_isShared_2347_; uint8_t v_isSharedCheck_2351_; 
v_a_2344_ = lean_ctor_get(v___x_2343_, 0);
v_isSharedCheck_2351_ = !lean_is_exclusive(v___x_2343_);
if (v_isSharedCheck_2351_ == 0)
{
v___x_2346_ = v___x_2343_;
v_isShared_2347_ = v_isSharedCheck_2351_;
goto v_resetjp_2345_;
}
else
{
lean_inc(v_a_2344_);
lean_dec(v___x_2343_);
v___x_2346_ = lean_box(0);
v_isShared_2347_ = v_isSharedCheck_2351_;
goto v_resetjp_2345_;
}
v_resetjp_2345_:
{
lean_object* v___x_2349_; 
if (v_isShared_2347_ == 0)
{
lean_ctor_set_tag(v___x_2346_, 1);
v___x_2349_ = v___x_2346_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2350_; 
v_reuseFailAlloc_2350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2350_, 0, v_a_2344_);
v___x_2349_ = v_reuseFailAlloc_2350_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
v___y_2284_ = v___y_2318_;
v___y_2285_ = v___y_2320_;
v___y_2286_ = v___y_2321_;
v___y_2287_ = v___x_2342_;
v___y_2288_ = v___y_2322_;
v___y_2289_ = v___y_2323_;
v___y_2290_ = v___y_2324_;
v___y_2291_ = v___y_2325_;
v___y_2292_ = v___y_2326_;
v___y_2293_ = v___y_2328_;
v___y_2294_ = v___y_2327_;
v___y_2295_ = v___y_2329_;
v___y_2296_ = v___y_2330_;
v___y_2297_ = v___y_2332_;
v___y_2298_ = v___y_2331_;
v___y_2299_ = v___y_2333_;
v___y_2300_ = v___y_2338_;
v___y_2301_ = v___y_2335_;
v___y_2302_ = v___y_2334_;
v___y_2303_ = v___y_2337_;
v___y_2304_ = v___y_2336_;
v_a_2305_ = v___x_2349_;
goto v___jp_2283_;
}
}
}
else
{
lean_object* v_a_2352_; lean_object* v___x_2354_; uint8_t v_isShared_2355_; uint8_t v_isSharedCheck_2359_; 
v_a_2352_ = lean_ctor_get(v___x_2343_, 0);
v_isSharedCheck_2359_ = !lean_is_exclusive(v___x_2343_);
if (v_isSharedCheck_2359_ == 0)
{
v___x_2354_ = v___x_2343_;
v_isShared_2355_ = v_isSharedCheck_2359_;
goto v_resetjp_2353_;
}
else
{
lean_inc(v_a_2352_);
lean_dec(v___x_2343_);
v___x_2354_ = lean_box(0);
v_isShared_2355_ = v_isSharedCheck_2359_;
goto v_resetjp_2353_;
}
v_resetjp_2353_:
{
lean_object* v___x_2357_; 
if (v_isShared_2355_ == 0)
{
lean_ctor_set_tag(v___x_2354_, 0);
v___x_2357_ = v___x_2354_;
goto v_reusejp_2356_;
}
else
{
lean_object* v_reuseFailAlloc_2358_; 
v_reuseFailAlloc_2358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2358_, 0, v_a_2352_);
v___x_2357_ = v_reuseFailAlloc_2358_;
goto v_reusejp_2356_;
}
v_reusejp_2356_:
{
v___y_2284_ = v___y_2318_;
v___y_2285_ = v___y_2320_;
v___y_2286_ = v___y_2321_;
v___y_2287_ = v___x_2342_;
v___y_2288_ = v___y_2322_;
v___y_2289_ = v___y_2323_;
v___y_2290_ = v___y_2324_;
v___y_2291_ = v___y_2325_;
v___y_2292_ = v___y_2326_;
v___y_2293_ = v___y_2328_;
v___y_2294_ = v___y_2327_;
v___y_2295_ = v___y_2329_;
v___y_2296_ = v___y_2330_;
v___y_2297_ = v___y_2332_;
v___y_2298_ = v___y_2331_;
v___y_2299_ = v___y_2333_;
v___y_2300_ = v___y_2338_;
v___y_2301_ = v___y_2335_;
v___y_2302_ = v___y_2334_;
v___y_2303_ = v___y_2337_;
v___y_2304_ = v___y_2336_;
v_a_2305_ = v___x_2357_;
goto v___jp_2283_;
}
}
}
}
else
{
lean_object* v___x_2360_; lean_object* v___x_2361_; 
v___x_2360_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2333_);
lean_inc_ref(v___y_2330_);
lean_inc(v___y_2337_);
lean_inc_ref(v___y_2321_);
lean_inc(v___y_2336_);
lean_inc_ref(v___y_2326_);
lean_inc(v___y_2331_);
lean_inc_ref(v___y_2334_);
lean_inc(v___y_2324_);
lean_inc(v___y_2318_);
lean_inc_ref(v___y_2325_);
v___x_2361_ = lean_apply_12(v___y_2319_, v___y_2325_, v___y_2318_, v___y_2324_, v___y_2334_, v___y_2331_, v___y_2326_, v___y_2336_, v___y_2321_, v___y_2337_, v___y_2330_, v___y_2333_, lean_box(0));
if (lean_ptr_tag(v___x_2361_) == 0)
{
lean_object* v_a_2362_; lean_object* v___x_2364_; uint8_t v_isShared_2365_; uint8_t v_isSharedCheck_2369_; 
v_a_2362_ = lean_ctor_get(v___x_2361_, 0);
v_isSharedCheck_2369_ = !lean_is_exclusive(v___x_2361_);
if (v_isSharedCheck_2369_ == 0)
{
v___x_2364_ = v___x_2361_;
v_isShared_2365_ = v_isSharedCheck_2369_;
goto v_resetjp_2363_;
}
else
{
lean_inc(v_a_2362_);
lean_dec(v___x_2361_);
v___x_2364_ = lean_box(0);
v_isShared_2365_ = v_isSharedCheck_2369_;
goto v_resetjp_2363_;
}
v_resetjp_2363_:
{
lean_object* v___x_2367_; 
if (v_isShared_2365_ == 0)
{
lean_ctor_set_tag(v___x_2364_, 1);
v___x_2367_ = v___x_2364_;
goto v_reusejp_2366_;
}
else
{
lean_object* v_reuseFailAlloc_2368_; 
v_reuseFailAlloc_2368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2368_, 0, v_a_2362_);
v___x_2367_ = v_reuseFailAlloc_2368_;
goto v_reusejp_2366_;
}
v_reusejp_2366_:
{
v___y_2253_ = v___y_2318_;
v___y_2254_ = v___y_2320_;
v___y_2255_ = v___y_2321_;
v___y_2256_ = v___x_2360_;
v___y_2257_ = v___y_2322_;
v___y_2258_ = v___y_2323_;
v___y_2259_ = v___y_2324_;
v___y_2260_ = v___y_2325_;
v___y_2261_ = v___y_2326_;
v___y_2262_ = v___y_2328_;
v___y_2263_ = v___y_2327_;
v___y_2264_ = v___y_2329_;
v___y_2265_ = v___y_2330_;
v___y_2266_ = v___y_2332_;
v___y_2267_ = v___y_2331_;
v___y_2268_ = v___y_2333_;
v___y_2269_ = v___y_2338_;
v___y_2270_ = v___y_2335_;
v___y_2271_ = v___y_2334_;
v___y_2272_ = v___y_2337_;
v___y_2273_ = v___y_2336_;
v_a_2274_ = v___x_2367_;
goto v___jp_2252_;
}
}
}
else
{
lean_object* v_a_2370_; lean_object* v___x_2372_; uint8_t v_isShared_2373_; uint8_t v_isSharedCheck_2377_; 
v_a_2370_ = lean_ctor_get(v___x_2361_, 0);
v_isSharedCheck_2377_ = !lean_is_exclusive(v___x_2361_);
if (v_isSharedCheck_2377_ == 0)
{
v___x_2372_ = v___x_2361_;
v_isShared_2373_ = v_isSharedCheck_2377_;
goto v_resetjp_2371_;
}
else
{
lean_inc(v_a_2370_);
lean_dec(v___x_2361_);
v___x_2372_ = lean_box(0);
v_isShared_2373_ = v_isSharedCheck_2377_;
goto v_resetjp_2371_;
}
v_resetjp_2371_:
{
lean_object* v___x_2375_; 
if (v_isShared_2373_ == 0)
{
lean_ctor_set_tag(v___x_2372_, 0);
v___x_2375_ = v___x_2372_;
goto v_reusejp_2374_;
}
else
{
lean_object* v_reuseFailAlloc_2376_; 
v_reuseFailAlloc_2376_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2376_, 0, v_a_2370_);
v___x_2375_ = v_reuseFailAlloc_2376_;
goto v_reusejp_2374_;
}
v_reusejp_2374_:
{
v___y_2253_ = v___y_2318_;
v___y_2254_ = v___y_2320_;
v___y_2255_ = v___y_2321_;
v___y_2256_ = v___x_2360_;
v___y_2257_ = v___y_2322_;
v___y_2258_ = v___y_2323_;
v___y_2259_ = v___y_2324_;
v___y_2260_ = v___y_2325_;
v___y_2261_ = v___y_2326_;
v___y_2262_ = v___y_2328_;
v___y_2263_ = v___y_2327_;
v___y_2264_ = v___y_2329_;
v___y_2265_ = v___y_2330_;
v___y_2266_ = v___y_2332_;
v___y_2267_ = v___y_2331_;
v___y_2268_ = v___y_2333_;
v___y_2269_ = v___y_2338_;
v___y_2270_ = v___y_2335_;
v___y_2271_ = v___y_2334_;
v___y_2272_ = v___y_2337_;
v___y_2273_ = v___y_2336_;
v_a_2274_ = v___x_2375_;
goto v___jp_2252_;
}
}
}
}
}
v___jp_2378_:
{
if (v_enums_2381_ == 0)
{
v___y_2201_ = v___y_2379_;
v_fixedInt_2202_ = v_fixedInt_2380_;
v___y_2203_ = v___y_2382_;
v___y_2204_ = v___y_2383_;
v___y_2205_ = v___y_2384_;
v___y_2206_ = v___y_2385_;
v___y_2207_ = v___y_2386_;
v___y_2208_ = v___y_2387_;
v___y_2209_ = v___y_2388_;
v___y_2210_ = v___y_2389_;
v___y_2211_ = v___y_2390_;
v___y_2212_ = v___y_2391_;
v___y_2213_ = v___y_2392_;
v___y_2214_ = v___y_2393_;
goto v___jp_2200_;
}
else
{
lean_object* v___x_2394_; lean_object* v_toCold_2395_; lean_object* v_options_2396_; uint8_t v_hasTrace_2397_; 
v___x_2394_ = l_Lean_Meta_Tactic_BVDecide_Normalize_enumsPass;
v_toCold_2395_ = lean_ctor_get(v___y_2392_, 0);
v_options_2396_ = lean_ctor_get(v_toCold_2395_, 2);
v_hasTrace_2397_ = lean_ctor_get_uint8(v_options_2396_, sizeof(void*)*1);
if (v_hasTrace_2397_ == 0)
{
lean_object* v_run_x27_2398_; lean_object* v___x_2399_; 
v_run_x27_2398_ = lean_ctor_get(v___x_2394_, 1);
lean_inc_ref(v_run_x27_2398_);
lean_inc(v___y_2393_);
lean_inc_ref(v___y_2392_);
lean_inc(v___y_2391_);
lean_inc_ref(v___y_2390_);
lean_inc(v___y_2389_);
lean_inc_ref(v___y_2388_);
lean_inc(v___y_2387_);
lean_inc_ref(v___y_2386_);
lean_inc(v___y_2385_);
lean_inc(v___y_2384_);
lean_inc_ref(v___y_2383_);
v___x_2399_ = lean_apply_12(v_run_x27_2398_, v___y_2383_, v___y_2384_, v___y_2385_, v___y_2386_, v___y_2387_, v___y_2388_, v___y_2389_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_, lean_box(0));
v___y_2233_ = v___y_2384_;
v___y_2234_ = v___y_2390_;
v___y_2235_ = v___y_2385_;
v___y_2236_ = v___y_2383_;
v___y_2237_ = v___y_2388_;
v___y_2238_ = v___y_2379_;
v___y_2239_ = v___y_2382_;
v___y_2240_ = v___y_2392_;
v___y_2241_ = v___y_2387_;
v___y_2242_ = v___y_2393_;
v___y_2243_ = v___y_2386_;
v___y_2244_ = v___y_2389_;
v___y_2245_ = v___y_2391_;
v___y_2246_ = v___x_2399_;
goto v___jp_2232_;
}
else
{
lean_object* v_name_2400_; lean_object* v_run_x27_2401_; lean_object* v_inheritedTraceOptions_2402_; lean_object* v___f_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; uint8_t v___x_2407_; 
v_name_2400_ = lean_ctor_get(v___x_2394_, 0);
v_run_x27_2401_ = lean_ctor_get(v___x_2394_, 1);
v_inheritedTraceOptions_2402_ = lean_ctor_get(v_toCold_2395_, 11);
lean_inc(v_name_2400_);
v___f_2403_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2403_, 0, v_name_2400_);
v___x_2404_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2405_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_2406_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2407_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2402_, v_options_2396_, v___x_2406_);
if (v___x_2407_ == 0)
{
lean_object* v___x_2408_; uint8_t v___x_2409_; 
v___x_2408_ = l_Lean_trace_profiler;
v___x_2409_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2396_, v___x_2408_);
if (v___x_2409_ == 0)
{
lean_object* v___x_2410_; 
lean_dec_ref(v___f_2403_);
lean_inc_ref(v_run_x27_2401_);
lean_inc(v___y_2393_);
lean_inc_ref(v___y_2392_);
lean_inc(v___y_2391_);
lean_inc_ref(v___y_2390_);
lean_inc(v___y_2389_);
lean_inc_ref(v___y_2388_);
lean_inc(v___y_2387_);
lean_inc_ref(v___y_2386_);
lean_inc(v___y_2385_);
lean_inc(v___y_2384_);
lean_inc_ref(v___y_2383_);
v___x_2410_ = lean_apply_12(v_run_x27_2401_, v___y_2383_, v___y_2384_, v___y_2385_, v___y_2386_, v___y_2387_, v___y_2388_, v___y_2389_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_, lean_box(0));
v___y_2233_ = v___y_2384_;
v___y_2234_ = v___y_2390_;
v___y_2235_ = v___y_2385_;
v___y_2236_ = v___y_2383_;
v___y_2237_ = v___y_2388_;
v___y_2238_ = v___y_2379_;
v___y_2239_ = v___y_2382_;
v___y_2240_ = v___y_2392_;
v___y_2241_ = v___y_2387_;
v___y_2242_ = v___y_2393_;
v___y_2243_ = v___y_2386_;
v___y_2244_ = v___y_2389_;
v___y_2245_ = v___y_2391_;
v___y_2246_ = v___x_2410_;
goto v___jp_2232_;
}
else
{
lean_inc_ref(v_run_x27_2401_);
v___y_2318_ = v___y_2384_;
v___y_2319_ = v_run_x27_2401_;
v___y_2320_ = v___x_2404_;
v___y_2321_ = v___y_2390_;
v___y_2322_ = v___f_2403_;
v___y_2323_ = v___x_2407_;
v___y_2324_ = v___y_2385_;
v___y_2325_ = v___y_2383_;
v___y_2326_ = v___y_2388_;
v___y_2327_ = v_options_2396_;
v___y_2328_ = v___y_2379_;
v___y_2329_ = v___y_2382_;
v___y_2330_ = v___y_2392_;
v___y_2331_ = v___y_2387_;
v___y_2332_ = v_hasTrace_2397_;
v___y_2333_ = v___y_2393_;
v___y_2334_ = v___y_2386_;
v___y_2335_ = v___x_2405_;
v___y_2336_ = v___y_2389_;
v___y_2337_ = v___y_2391_;
goto v___jp_2317_;
}
}
else
{
lean_inc_ref(v_run_x27_2401_);
v___y_2318_ = v___y_2384_;
v___y_2319_ = v_run_x27_2401_;
v___y_2320_ = v___x_2404_;
v___y_2321_ = v___y_2390_;
v___y_2322_ = v___f_2403_;
v___y_2323_ = v___x_2407_;
v___y_2324_ = v___y_2385_;
v___y_2325_ = v___y_2383_;
v___y_2326_ = v___y_2388_;
v___y_2327_ = v_options_2396_;
v___y_2328_ = v___y_2379_;
v___y_2329_ = v___y_2382_;
v___y_2330_ = v___y_2392_;
v___y_2331_ = v___y_2387_;
v___y_2332_ = v_hasTrace_2397_;
v___y_2333_ = v___y_2393_;
v___y_2334_ = v___y_2386_;
v___y_2335_ = v___x_2405_;
v___y_2336_ = v___y_2389_;
v___y_2337_ = v___y_2391_;
goto v___jp_2317_;
}
}
}
}
v___jp_2411_:
{
if (lean_ptr_tag(v___y_2425_) == 0)
{
lean_object* v_a_2426_; uint8_t v___x_2427_; 
v_a_2426_ = lean_ctor_get(v___y_2425_, 0);
lean_inc(v_a_2426_);
lean_dec_ref_known(v___y_2425_, 1);
v___x_2427_ = lean_unbox(v_a_2426_);
lean_dec(v_a_2426_);
if (v___x_2427_ == 0)
{
uint8_t v_fixedInt_2428_; uint8_t v_enums_2429_; 
v_fixedInt_2428_ = lean_ctor_get_uint8(v___y_2418_, sizeof(void*)*3 + 6);
v_enums_2429_ = lean_ctor_get_uint8(v___y_2418_, sizeof(void*)*3 + 7);
v___y_2379_ = v___y_2418_;
v_fixedInt_2380_ = v_fixedInt_2428_;
v_enums_2381_ = v_enums_2429_;
v___y_2382_ = v___y_2420_;
v___y_2383_ = v___y_2413_;
v___y_2384_ = v___y_2424_;
v___y_2385_ = v___y_2419_;
v___y_2386_ = v___y_2421_;
v___y_2387_ = v___y_2412_;
v___y_2388_ = v___y_2416_;
v___y_2389_ = v___y_2414_;
v___y_2390_ = v___y_2422_;
v___y_2391_ = v___y_2423_;
v___y_2392_ = v___y_2417_;
v___y_2393_ = v___y_2415_;
goto v___jp_2378_;
}
else
{
uint8_t v_tag_2430_; lean_object* v___x_2431_; 
v_tag_2430_ = 0;
v___x_2431_ = lean_box(v___y_2420_);
struct lean_results_1 _res = {v___x_2431_, v_tag_2430_};
return _res;
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2425_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2425_);
lean_dec_ref(v___y_2425_);
return _res;
}
}
v___jp_2432_:
{
lean_object* v___x_2455_; double v___x_2456_; double v___x_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; 
v___x_2455_ = lean_io_get_num_heartbeats();
v___x_2456_ = lean_float_of_nat(v___y_2447_);
lean_dec(v___y_2447_);
v___x_2457_ = lean_float_of_nat(v___x_2455_);
lean_dec(v___x_2455_);
v___x_2458_ = lean_box_float(v___x_2456_);
v___x_2459_ = lean_box_float(v___x_2457_);
v___x_2460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2460_, 0, v___x_2458_);
lean_ctor_set(v___x_2460_, 1, v___x_2459_);
v___x_2461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2461_, 0, v_a_2454_);
lean_ctor_set(v___x_2461_, 1, v___x_2460_);
lean_inc_ref(v___y_2439_);
lean_inc(v___y_2433_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2433_, v___y_2450_, v___y_2439_, v___y_2444_, v___y_2449_, v___y_2445_, v___y_2452_, v___x_2461_, v___y_2437_, v___y_2453_, v___y_2443_, v___y_2446_, v___y_2434_, v___y_2438_, v___y_2436_, v___y_2448_, v___y_2451_, v___y_2440_, v___y_2435_);
v___x_2462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2462_, 0, _res.v0);
}
v___y_2412_ = v___y_2434_;
v___y_2413_ = v___y_2437_;
v___y_2414_ = v___y_2436_;
v___y_2415_ = v___y_2435_;
v___y_2416_ = v___y_2438_;
v___y_2417_ = v___y_2440_;
v___y_2418_ = v___y_2441_;
v___y_2419_ = v___y_2443_;
v___y_2420_ = v___y_2442_;
v___y_2421_ = v___y_2446_;
v___y_2422_ = v___y_2448_;
v___y_2423_ = v___y_2451_;
v___y_2424_ = v___y_2453_;
v___y_2425_ = v___x_2462_;
goto v___jp_2411_;
}
v___jp_2463_:
{
lean_object* v___x_2486_; double v___x_2487_; double v___x_2488_; double v___x_2489_; double v___x_2490_; double v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; 
v___x_2486_ = lean_io_mono_nanos_now();
v___x_2487_ = lean_float_of_nat(v___y_2484_);
lean_dec(v___y_2484_);
v___x_2488_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2489_ = lean_float_div(v___x_2487_, v___x_2488_);
v___x_2490_ = lean_float_of_nat(v___x_2486_);
lean_dec(v___x_2486_);
v___x_2491_ = lean_float_div(v___x_2490_, v___x_2488_);
v___x_2492_ = lean_box_float(v___x_2489_);
v___x_2493_ = lean_box_float(v___x_2491_);
v___x_2494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2494_, 0, v___x_2492_);
lean_ctor_set(v___x_2494_, 1, v___x_2493_);
v___x_2495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2495_, 0, v_a_2485_);
lean_ctor_set(v___x_2495_, 1, v___x_2494_);
lean_inc_ref(v___y_2470_);
lean_inc(v___y_2464_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2464_, v___y_2480_, v___y_2470_, v___y_2475_, v___y_2479_, v___y_2476_, v___y_2482_, v___x_2495_, v___y_2468_, v___y_2483_, v___y_2474_, v___y_2477_, v___y_2465_, v___y_2469_, v___y_2467_, v___y_2478_, v___y_2481_, v___y_2471_, v___y_2466_);
v___x_2496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2496_, 0, _res.v0);
}
v___y_2412_ = v___y_2465_;
v___y_2413_ = v___y_2468_;
v___y_2414_ = v___y_2467_;
v___y_2415_ = v___y_2466_;
v___y_2416_ = v___y_2469_;
v___y_2417_ = v___y_2471_;
v___y_2418_ = v___y_2472_;
v___y_2419_ = v___y_2474_;
v___y_2420_ = v___y_2473_;
v___y_2421_ = v___y_2477_;
v___y_2422_ = v___y_2478_;
v___y_2423_ = v___y_2481_;
v___y_2424_ = v___y_2483_;
v___y_2425_ = v___x_2496_;
goto v___jp_2411_;
}
v___jp_2497_:
{
lean_object* v___y_2518_; uint8_t v___y_2519_; lean_object* v___x_2520_; uint8_t v___x_2521_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2500_);
v___y_2518_ = _res.v0;
v___y_2519_ = _res.v1;
}
v___x_2520_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2521_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2509_, v___x_2520_);
if (v___x_2521_ == 0)
{
lean_object* v___x_2522_; lean_object* v___x_2523_; 
v___x_2522_ = lean_io_mono_nanos_now();
lean_inc(v___y_2500_);
lean_inc_ref(v___y_2505_);
lean_inc(v___y_2516_);
lean_inc_ref(v___y_2512_);
lean_inc(v___y_2501_);
lean_inc_ref(v___y_2503_);
lean_inc(v___y_2499_);
lean_inc_ref(v___y_2510_);
lean_inc(v___y_2508_);
lean_inc(v___y_2517_);
lean_inc_ref(v___y_2502_);
v___x_2523_ = lean_apply_12(v___y_2513_, v___y_2502_, v___y_2517_, v___y_2508_, v___y_2510_, v___y_2499_, v___y_2503_, v___y_2501_, v___y_2512_, v___y_2516_, v___y_2505_, v___y_2500_, lean_box(0));
if (lean_ptr_tag(v___x_2523_) == 0)
{
lean_object* v_a_2524_; lean_object* v___x_2526_; uint8_t v_isShared_2527_; uint8_t v_isSharedCheck_2531_; 
v_a_2524_ = lean_ctor_get(v___x_2523_, 0);
v_isSharedCheck_2531_ = !lean_is_exclusive(v___x_2523_);
if (v_isSharedCheck_2531_ == 0)
{
v___x_2526_ = v___x_2523_;
v_isShared_2527_ = v_isSharedCheck_2531_;
goto v_resetjp_2525_;
}
else
{
lean_inc(v_a_2524_);
lean_dec(v___x_2523_);
v___x_2526_ = lean_box(0);
v_isShared_2527_ = v_isSharedCheck_2531_;
goto v_resetjp_2525_;
}
v_resetjp_2525_:
{
lean_object* v___x_2529_; 
if (v_isShared_2527_ == 0)
{
lean_ctor_set_tag(v___x_2526_, 1);
v___x_2529_ = v___x_2526_;
goto v_reusejp_2528_;
}
else
{
lean_object* v_reuseFailAlloc_2530_; 
v_reuseFailAlloc_2530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2530_, 0, v_a_2524_);
v___x_2529_ = v_reuseFailAlloc_2530_;
goto v_reusejp_2528_;
}
v_reusejp_2528_:
{
v___y_2464_ = v___y_2498_;
v___y_2465_ = v___y_2499_;
v___y_2466_ = v___y_2500_;
v___y_2467_ = v___y_2501_;
v___y_2468_ = v___y_2502_;
v___y_2469_ = v___y_2503_;
v___y_2470_ = v___y_2504_;
v___y_2471_ = v___y_2505_;
v___y_2472_ = v___y_2506_;
v___y_2473_ = v___y_2507_;
v___y_2474_ = v___y_2508_;
v___y_2475_ = v___y_2509_;
v___y_2476_ = v___y_2518_;
v___y_2477_ = v___y_2510_;
v___y_2478_ = v___y_2512_;
v___y_2479_ = v___y_2511_;
v___y_2480_ = v___y_2514_;
v___y_2481_ = v___y_2516_;
v___y_2482_ = v___y_2515_;
v___y_2483_ = v___y_2517_;
v___y_2484_ = v___x_2522_;
v_a_2485_ = v___x_2529_;
goto v___jp_2463_;
}
}
}
else
{
lean_object* v_a_2532_; lean_object* v___x_2534_; uint8_t v_isShared_2535_; uint8_t v_isSharedCheck_2539_; 
v_a_2532_ = lean_ctor_get(v___x_2523_, 0);
v_isSharedCheck_2539_ = !lean_is_exclusive(v___x_2523_);
if (v_isSharedCheck_2539_ == 0)
{
v___x_2534_ = v___x_2523_;
v_isShared_2535_ = v_isSharedCheck_2539_;
goto v_resetjp_2533_;
}
else
{
lean_inc(v_a_2532_);
lean_dec(v___x_2523_);
v___x_2534_ = lean_box(0);
v_isShared_2535_ = v_isSharedCheck_2539_;
goto v_resetjp_2533_;
}
v_resetjp_2533_:
{
lean_object* v___x_2537_; 
if (v_isShared_2535_ == 0)
{
lean_ctor_set_tag(v___x_2534_, 0);
v___x_2537_ = v___x_2534_;
goto v_reusejp_2536_;
}
else
{
lean_object* v_reuseFailAlloc_2538_; 
v_reuseFailAlloc_2538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2538_, 0, v_a_2532_);
v___x_2537_ = v_reuseFailAlloc_2538_;
goto v_reusejp_2536_;
}
v_reusejp_2536_:
{
v___y_2464_ = v___y_2498_;
v___y_2465_ = v___y_2499_;
v___y_2466_ = v___y_2500_;
v___y_2467_ = v___y_2501_;
v___y_2468_ = v___y_2502_;
v___y_2469_ = v___y_2503_;
v___y_2470_ = v___y_2504_;
v___y_2471_ = v___y_2505_;
v___y_2472_ = v___y_2506_;
v___y_2473_ = v___y_2507_;
v___y_2474_ = v___y_2508_;
v___y_2475_ = v___y_2509_;
v___y_2476_ = v___y_2518_;
v___y_2477_ = v___y_2510_;
v___y_2478_ = v___y_2512_;
v___y_2479_ = v___y_2511_;
v___y_2480_ = v___y_2514_;
v___y_2481_ = v___y_2516_;
v___y_2482_ = v___y_2515_;
v___y_2483_ = v___y_2517_;
v___y_2484_ = v___x_2522_;
v_a_2485_ = v___x_2537_;
goto v___jp_2463_;
}
}
}
}
else
{
lean_object* v___x_2540_; lean_object* v___x_2541_; 
v___x_2540_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2500_);
lean_inc_ref(v___y_2505_);
lean_inc(v___y_2516_);
lean_inc_ref(v___y_2512_);
lean_inc(v___y_2501_);
lean_inc_ref(v___y_2503_);
lean_inc(v___y_2499_);
lean_inc_ref(v___y_2510_);
lean_inc(v___y_2508_);
lean_inc(v___y_2517_);
lean_inc_ref(v___y_2502_);
v___x_2541_ = lean_apply_12(v___y_2513_, v___y_2502_, v___y_2517_, v___y_2508_, v___y_2510_, v___y_2499_, v___y_2503_, v___y_2501_, v___y_2512_, v___y_2516_, v___y_2505_, v___y_2500_, lean_box(0));
if (lean_ptr_tag(v___x_2541_) == 0)
{
lean_object* v_a_2542_; lean_object* v___x_2544_; uint8_t v_isShared_2545_; uint8_t v_isSharedCheck_2549_; 
v_a_2542_ = lean_ctor_get(v___x_2541_, 0);
v_isSharedCheck_2549_ = !lean_is_exclusive(v___x_2541_);
if (v_isSharedCheck_2549_ == 0)
{
v___x_2544_ = v___x_2541_;
v_isShared_2545_ = v_isSharedCheck_2549_;
goto v_resetjp_2543_;
}
else
{
lean_inc(v_a_2542_);
lean_dec(v___x_2541_);
v___x_2544_ = lean_box(0);
v_isShared_2545_ = v_isSharedCheck_2549_;
goto v_resetjp_2543_;
}
v_resetjp_2543_:
{
lean_object* v___x_2547_; 
if (v_isShared_2545_ == 0)
{
lean_ctor_set_tag(v___x_2544_, 1);
v___x_2547_ = v___x_2544_;
goto v_reusejp_2546_;
}
else
{
lean_object* v_reuseFailAlloc_2548_; 
v_reuseFailAlloc_2548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2548_, 0, v_a_2542_);
v___x_2547_ = v_reuseFailAlloc_2548_;
goto v_reusejp_2546_;
}
v_reusejp_2546_:
{
v___y_2433_ = v___y_2498_;
v___y_2434_ = v___y_2499_;
v___y_2435_ = v___y_2500_;
v___y_2436_ = v___y_2501_;
v___y_2437_ = v___y_2502_;
v___y_2438_ = v___y_2503_;
v___y_2439_ = v___y_2504_;
v___y_2440_ = v___y_2505_;
v___y_2441_ = v___y_2506_;
v___y_2442_ = v___y_2507_;
v___y_2443_ = v___y_2508_;
v___y_2444_ = v___y_2509_;
v___y_2445_ = v___y_2518_;
v___y_2446_ = v___y_2510_;
v___y_2447_ = v___x_2540_;
v___y_2448_ = v___y_2512_;
v___y_2449_ = v___y_2511_;
v___y_2450_ = v___y_2514_;
v___y_2451_ = v___y_2516_;
v___y_2452_ = v___y_2515_;
v___y_2453_ = v___y_2517_;
v_a_2454_ = v___x_2547_;
goto v___jp_2432_;
}
}
}
else
{
lean_object* v_a_2550_; lean_object* v___x_2552_; uint8_t v_isShared_2553_; uint8_t v_isSharedCheck_2557_; 
v_a_2550_ = lean_ctor_get(v___x_2541_, 0);
v_isSharedCheck_2557_ = !lean_is_exclusive(v___x_2541_);
if (v_isSharedCheck_2557_ == 0)
{
v___x_2552_ = v___x_2541_;
v_isShared_2553_ = v_isSharedCheck_2557_;
goto v_resetjp_2551_;
}
else
{
lean_inc(v_a_2550_);
lean_dec(v___x_2541_);
v___x_2552_ = lean_box(0);
v_isShared_2553_ = v_isSharedCheck_2557_;
goto v_resetjp_2551_;
}
v_resetjp_2551_:
{
lean_object* v___x_2555_; 
if (v_isShared_2553_ == 0)
{
lean_ctor_set_tag(v___x_2552_, 0);
v___x_2555_ = v___x_2552_;
goto v_reusejp_2554_;
}
else
{
lean_object* v_reuseFailAlloc_2556_; 
v_reuseFailAlloc_2556_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2556_, 0, v_a_2550_);
v___x_2555_ = v_reuseFailAlloc_2556_;
goto v_reusejp_2554_;
}
v_reusejp_2554_:
{
v___y_2433_ = v___y_2498_;
v___y_2434_ = v___y_2499_;
v___y_2435_ = v___y_2500_;
v___y_2436_ = v___y_2501_;
v___y_2437_ = v___y_2502_;
v___y_2438_ = v___y_2503_;
v___y_2439_ = v___y_2504_;
v___y_2440_ = v___y_2505_;
v___y_2441_ = v___y_2506_;
v___y_2442_ = v___y_2507_;
v___y_2443_ = v___y_2508_;
v___y_2444_ = v___y_2509_;
v___y_2445_ = v___y_2518_;
v___y_2446_ = v___y_2510_;
v___y_2447_ = v___x_2540_;
v___y_2448_ = v___y_2512_;
v___y_2449_ = v___y_2511_;
v___y_2450_ = v___y_2514_;
v___y_2451_ = v___y_2516_;
v___y_2452_ = v___y_2515_;
v___y_2453_ = v___y_2517_;
v_a_2454_ = v___x_2555_;
goto v___jp_2432_;
}
}
}
}
}
v___jp_2558_:
{
if (v_structures_2560_ == 0)
{
v___y_2379_ = v___y_2559_;
v_fixedInt_2380_ = v_fixedInt_2561_;
v_enums_2381_ = v_enums_2562_;
v___y_2382_ = v___y_2563_;
v___y_2383_ = v___y_2564_;
v___y_2384_ = v___y_2565_;
v___y_2385_ = v___y_2566_;
v___y_2386_ = v___y_2567_;
v___y_2387_ = v___y_2568_;
v___y_2388_ = v___y_2569_;
v___y_2389_ = v___y_2570_;
v___y_2390_ = v___y_2571_;
v___y_2391_ = v___y_2572_;
v___y_2392_ = v___y_2573_;
v___y_2393_ = v___y_2574_;
goto v___jp_2378_;
}
else
{
lean_object* v___x_2575_; lean_object* v_toCold_2576_; lean_object* v_options_2577_; uint8_t v_hasTrace_2578_; 
v___x_2575_ = l_Lean_Meta_Tactic_BVDecide_Normalize_structuresPass;
v_toCold_2576_ = lean_ctor_get(v___y_2573_, 0);
v_options_2577_ = lean_ctor_get(v_toCold_2576_, 2);
v_hasTrace_2578_ = lean_ctor_get_uint8(v_options_2577_, sizeof(void*)*1);
if (v_hasTrace_2578_ == 0)
{
lean_object* v_run_x27_2579_; lean_object* v___x_2580_; 
v_run_x27_2579_ = lean_ctor_get(v___x_2575_, 1);
lean_inc_ref(v_run_x27_2579_);
lean_inc(v___y_2574_);
lean_inc_ref(v___y_2573_);
lean_inc(v___y_2572_);
lean_inc_ref(v___y_2571_);
lean_inc(v___y_2570_);
lean_inc_ref(v___y_2569_);
lean_inc(v___y_2568_);
lean_inc_ref(v___y_2567_);
lean_inc(v___y_2566_);
lean_inc(v___y_2565_);
lean_inc_ref(v___y_2564_);
v___x_2580_ = lean_apply_12(v_run_x27_2579_, v___y_2564_, v___y_2565_, v___y_2566_, v___y_2567_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_, lean_box(0));
v___y_2412_ = v___y_2568_;
v___y_2413_ = v___y_2564_;
v___y_2414_ = v___y_2570_;
v___y_2415_ = v___y_2574_;
v___y_2416_ = v___y_2569_;
v___y_2417_ = v___y_2573_;
v___y_2418_ = v___y_2559_;
v___y_2419_ = v___y_2566_;
v___y_2420_ = v___y_2563_;
v___y_2421_ = v___y_2567_;
v___y_2422_ = v___y_2571_;
v___y_2423_ = v___y_2572_;
v___y_2424_ = v___y_2565_;
v___y_2425_ = v___x_2580_;
goto v___jp_2411_;
}
else
{
lean_object* v_name_2581_; lean_object* v_run_x27_2582_; lean_object* v_inheritedTraceOptions_2583_; lean_object* v___f_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; uint8_t v___x_2588_; 
v_name_2581_ = lean_ctor_get(v___x_2575_, 0);
v_run_x27_2582_ = lean_ctor_get(v___x_2575_, 1);
v_inheritedTraceOptions_2583_ = lean_ctor_get(v_toCold_2576_, 11);
lean_inc(v_name_2581_);
v___f_2584_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2584_, 0, v_name_2581_);
v___x_2585_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2586_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_2587_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2588_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2583_, v_options_2577_, v___x_2587_);
if (v___x_2588_ == 0)
{
lean_object* v___x_2589_; uint8_t v___x_2590_; 
v___x_2589_ = l_Lean_trace_profiler;
v___x_2590_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2577_, v___x_2589_);
if (v___x_2590_ == 0)
{
lean_object* v___x_2591_; 
lean_dec_ref(v___f_2584_);
lean_inc_ref(v_run_x27_2582_);
lean_inc(v___y_2574_);
lean_inc_ref(v___y_2573_);
lean_inc(v___y_2572_);
lean_inc_ref(v___y_2571_);
lean_inc(v___y_2570_);
lean_inc_ref(v___y_2569_);
lean_inc(v___y_2568_);
lean_inc_ref(v___y_2567_);
lean_inc(v___y_2566_);
lean_inc(v___y_2565_);
lean_inc_ref(v___y_2564_);
v___x_2591_ = lean_apply_12(v_run_x27_2582_, v___y_2564_, v___y_2565_, v___y_2566_, v___y_2567_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_, lean_box(0));
v___y_2412_ = v___y_2568_;
v___y_2413_ = v___y_2564_;
v___y_2414_ = v___y_2570_;
v___y_2415_ = v___y_2574_;
v___y_2416_ = v___y_2569_;
v___y_2417_ = v___y_2573_;
v___y_2418_ = v___y_2559_;
v___y_2419_ = v___y_2566_;
v___y_2420_ = v___y_2563_;
v___y_2421_ = v___y_2567_;
v___y_2422_ = v___y_2571_;
v___y_2423_ = v___y_2572_;
v___y_2424_ = v___y_2565_;
v___y_2425_ = v___x_2591_;
goto v___jp_2411_;
}
else
{
lean_inc_ref(v_run_x27_2582_);
v___y_2498_ = v___x_2585_;
v___y_2499_ = v___y_2568_;
v___y_2500_ = v___y_2574_;
v___y_2501_ = v___y_2570_;
v___y_2502_ = v___y_2564_;
v___y_2503_ = v___y_2569_;
v___y_2504_ = v___x_2586_;
v___y_2505_ = v___y_2573_;
v___y_2506_ = v___y_2559_;
v___y_2507_ = v___y_2563_;
v___y_2508_ = v___y_2566_;
v___y_2509_ = v_options_2577_;
v___y_2510_ = v___y_2567_;
v___y_2511_ = v___x_2588_;
v___y_2512_ = v___y_2571_;
v___y_2513_ = v_run_x27_2582_;
v___y_2514_ = v_hasTrace_2578_;
v___y_2515_ = v___f_2584_;
v___y_2516_ = v___y_2572_;
v___y_2517_ = v___y_2565_;
goto v___jp_2497_;
}
}
else
{
lean_inc_ref(v_run_x27_2582_);
v___y_2498_ = v___x_2585_;
v___y_2499_ = v___y_2568_;
v___y_2500_ = v___y_2574_;
v___y_2501_ = v___y_2570_;
v___y_2502_ = v___y_2564_;
v___y_2503_ = v___y_2569_;
v___y_2504_ = v___x_2586_;
v___y_2505_ = v___y_2573_;
v___y_2506_ = v___y_2559_;
v___y_2507_ = v___y_2563_;
v___y_2508_ = v___y_2566_;
v___y_2509_ = v_options_2577_;
v___y_2510_ = v___y_2567_;
v___y_2511_ = v___x_2588_;
v___y_2512_ = v___y_2571_;
v___y_2513_ = v_run_x27_2582_;
v___y_2514_ = v_hasTrace_2578_;
v___y_2515_ = v___f_2584_;
v___y_2516_ = v___y_2572_;
v___y_2517_ = v___y_2565_;
goto v___jp_2497_;
}
}
}
}
v___jp_2592_:
{
if (lean_ptr_tag(v___y_2606_) == 0)
{
lean_object* v_a_2607_; uint8_t v___x_2608_; 
v_a_2607_ = lean_ctor_get(v___y_2606_, 0);
lean_inc(v_a_2607_);
lean_dec_ref_known(v___y_2606_, 1);
v___x_2608_ = lean_unbox(v_a_2607_);
lean_dec(v_a_2607_);
if (v___x_2608_ == 0)
{
uint8_t v_structures_2609_; uint8_t v_fixedInt_2610_; uint8_t v_enums_2611_; 
v_structures_2609_ = lean_ctor_get_uint8(v___y_2598_, sizeof(void*)*3 + 5);
v_fixedInt_2610_ = lean_ctor_get_uint8(v___y_2598_, sizeof(void*)*3 + 6);
v_enums_2611_ = lean_ctor_get_uint8(v___y_2598_, sizeof(void*)*3 + 7);
v___y_2559_ = v___y_2598_;
v_structures_2560_ = v_structures_2609_;
v_fixedInt_2561_ = v_fixedInt_2610_;
v_enums_2562_ = v_enums_2611_;
v___y_2563_ = v___y_2600_;
v___y_2564_ = v___y_2595_;
v___y_2565_ = v___y_2604_;
v___y_2566_ = v___y_2602_;
v___y_2567_ = v___y_2599_;
v___y_2568_ = v___y_2596_;
v___y_2569_ = v___y_2601_;
v___y_2570_ = v___y_2597_;
v___y_2571_ = v___y_2603_;
v___y_2572_ = v___y_2605_;
v___y_2573_ = v___y_2594_;
v___y_2574_ = v___y_2593_;
goto v___jp_2558_;
}
else
{
uint8_t v_tag_2612_; lean_object* v___x_2613_; 
v_tag_2612_ = 0;
v___x_2613_ = lean_box(v___y_2600_);
struct lean_results_1 _res = {v___x_2613_, v_tag_2612_};
return _res;
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2606_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2606_);
lean_dec_ref(v___y_2606_);
return _res;
}
}
v___jp_2614_:
{
lean_object* v___x_2637_; double v___x_2638_; double v___x_2639_; double v___x_2640_; double v___x_2641_; double v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; 
v___x_2637_ = lean_io_mono_nanos_now();
v___x_2638_ = lean_float_of_nat(v___y_2633_);
lean_dec(v___y_2633_);
v___x_2639_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2640_ = lean_float_div(v___x_2638_, v___x_2639_);
v___x_2641_ = lean_float_of_nat(v___x_2637_);
lean_dec(v___x_2637_);
v___x_2642_ = lean_float_div(v___x_2641_, v___x_2639_);
v___x_2643_ = lean_box_float(v___x_2640_);
v___x_2644_ = lean_box_float(v___x_2642_);
v___x_2645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2645_, 0, v___x_2643_);
lean_ctor_set(v___x_2645_, 1, v___x_2644_);
v___x_2646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2646_, 0, v_a_2636_);
lean_ctor_set(v___x_2646_, 1, v___x_2645_);
lean_inc_ref(v___y_2621_);
lean_inc(v___y_2627_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2627_, v___y_2632_, v___y_2621_, v___y_2629_, v___y_2628_, v___y_2622_, v___y_2617_, v___x_2646_, v___y_2618_, v___y_2634_, v___y_2630_, v___y_2625_, v___y_2619_, v___y_2626_, v___y_2620_, v___y_2631_, v___y_2635_, v___y_2616_, v___y_2615_);
v___x_2647_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2647_, 0, _res.v0);
}
v___y_2593_ = v___y_2615_;
v___y_2594_ = v___y_2616_;
v___y_2595_ = v___y_2618_;
v___y_2596_ = v___y_2619_;
v___y_2597_ = v___y_2620_;
v___y_2598_ = v___y_2623_;
v___y_2599_ = v___y_2625_;
v___y_2600_ = v___y_2624_;
v___y_2601_ = v___y_2626_;
v___y_2602_ = v___y_2630_;
v___y_2603_ = v___y_2631_;
v___y_2604_ = v___y_2634_;
v___y_2605_ = v___y_2635_;
v___y_2606_ = v___x_2647_;
goto v___jp_2592_;
}
v___jp_2648_:
{
lean_object* v___x_2671_; double v___x_2672_; double v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; 
v___x_2671_ = lean_io_get_num_heartbeats();
v___x_2672_ = lean_float_of_nat(v___y_2661_);
lean_dec(v___y_2661_);
v___x_2673_ = lean_float_of_nat(v___x_2671_);
lean_dec(v___x_2671_);
v___x_2674_ = lean_box_float(v___x_2672_);
v___x_2675_ = lean_box_float(v___x_2673_);
v___x_2676_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2676_, 0, v___x_2674_);
lean_ctor_set(v___x_2676_, 1, v___x_2675_);
v___x_2677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2677_, 0, v_a_2670_);
lean_ctor_set(v___x_2677_, 1, v___x_2676_);
lean_inc_ref(v___y_2655_);
lean_inc(v___y_2662_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2662_, v___y_2667_, v___y_2655_, v___y_2664_, v___y_2663_, v___y_2656_, v___y_2651_, v___x_2677_, v___y_2652_, v___y_2668_, v___y_2665_, v___y_2659_, v___y_2653_, v___y_2660_, v___y_2654_, v___y_2666_, v___y_2669_, v___y_2650_, v___y_2649_);
v___x_2678_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2678_, 0, _res.v0);
}
v___y_2593_ = v___y_2649_;
v___y_2594_ = v___y_2650_;
v___y_2595_ = v___y_2652_;
v___y_2596_ = v___y_2653_;
v___y_2597_ = v___y_2654_;
v___y_2598_ = v___y_2657_;
v___y_2599_ = v___y_2659_;
v___y_2600_ = v___y_2658_;
v___y_2601_ = v___y_2660_;
v___y_2602_ = v___y_2665_;
v___y_2603_ = v___y_2666_;
v___y_2604_ = v___y_2668_;
v___y_2605_ = v___y_2669_;
v___y_2606_ = v___x_2678_;
goto v___jp_2592_;
}
v___jp_2679_:
{
lean_object* v___y_2700_; uint8_t v___y_2701_; lean_object* v___x_2702_; uint8_t v___x_2703_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2680_);
v___y_2700_ = _res.v0;
v___y_2701_ = _res.v1;
}
v___x_2702_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2703_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2695_, v___x_2702_);
if (v___x_2703_ == 0)
{
lean_object* v___x_2704_; lean_object* v___x_2705_; 
v___x_2704_ = lean_io_mono_nanos_now();
lean_inc(v___y_2680_);
lean_inc_ref(v___y_2681_);
lean_inc(v___y_2699_);
lean_inc_ref(v___y_2697_);
lean_inc(v___y_2685_);
lean_inc_ref(v___y_2692_);
lean_inc(v___y_2684_);
lean_inc_ref(v___y_2690_);
lean_inc(v___y_2694_);
lean_inc(v___y_2698_);
lean_inc_ref(v___y_2683_);
v___x_2705_ = lean_apply_12(v___y_2686_, v___y_2683_, v___y_2698_, v___y_2694_, v___y_2690_, v___y_2684_, v___y_2692_, v___y_2685_, v___y_2697_, v___y_2699_, v___y_2681_, v___y_2680_, lean_box(0));
if (lean_ptr_tag(v___x_2705_) == 0)
{
lean_object* v_a_2706_; lean_object* v___x_2708_; uint8_t v_isShared_2709_; uint8_t v_isSharedCheck_2713_; 
v_a_2706_ = lean_ctor_get(v___x_2705_, 0);
v_isSharedCheck_2713_ = !lean_is_exclusive(v___x_2705_);
if (v_isSharedCheck_2713_ == 0)
{
v___x_2708_ = v___x_2705_;
v_isShared_2709_ = v_isSharedCheck_2713_;
goto v_resetjp_2707_;
}
else
{
lean_inc(v_a_2706_);
lean_dec(v___x_2705_);
v___x_2708_ = lean_box(0);
v_isShared_2709_ = v_isSharedCheck_2713_;
goto v_resetjp_2707_;
}
v_resetjp_2707_:
{
lean_object* v___x_2711_; 
if (v_isShared_2709_ == 0)
{
lean_ctor_set_tag(v___x_2708_, 1);
v___x_2711_ = v___x_2708_;
goto v_reusejp_2710_;
}
else
{
lean_object* v_reuseFailAlloc_2712_; 
v_reuseFailAlloc_2712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2712_, 0, v_a_2706_);
v___x_2711_ = v_reuseFailAlloc_2712_;
goto v_reusejp_2710_;
}
v_reusejp_2710_:
{
v___y_2615_ = v___y_2680_;
v___y_2616_ = v___y_2681_;
v___y_2617_ = v___y_2682_;
v___y_2618_ = v___y_2683_;
v___y_2619_ = v___y_2684_;
v___y_2620_ = v___y_2685_;
v___y_2621_ = v___y_2687_;
v___y_2622_ = v___y_2700_;
v___y_2623_ = v___y_2688_;
v___y_2624_ = v___y_2689_;
v___y_2625_ = v___y_2690_;
v___y_2626_ = v___y_2692_;
v___y_2627_ = v___y_2691_;
v___y_2628_ = v___y_2693_;
v___y_2629_ = v___y_2695_;
v___y_2630_ = v___y_2694_;
v___y_2631_ = v___y_2697_;
v___y_2632_ = v___y_2696_;
v___y_2633_ = v___x_2704_;
v___y_2634_ = v___y_2698_;
v___y_2635_ = v___y_2699_;
v_a_2636_ = v___x_2711_;
goto v___jp_2614_;
}
}
}
else
{
lean_object* v_a_2714_; lean_object* v___x_2716_; uint8_t v_isShared_2717_; uint8_t v_isSharedCheck_2721_; 
v_a_2714_ = lean_ctor_get(v___x_2705_, 0);
v_isSharedCheck_2721_ = !lean_is_exclusive(v___x_2705_);
if (v_isSharedCheck_2721_ == 0)
{
v___x_2716_ = v___x_2705_;
v_isShared_2717_ = v_isSharedCheck_2721_;
goto v_resetjp_2715_;
}
else
{
lean_inc(v_a_2714_);
lean_dec(v___x_2705_);
v___x_2716_ = lean_box(0);
v_isShared_2717_ = v_isSharedCheck_2721_;
goto v_resetjp_2715_;
}
v_resetjp_2715_:
{
lean_object* v___x_2719_; 
if (v_isShared_2717_ == 0)
{
lean_ctor_set_tag(v___x_2716_, 0);
v___x_2719_ = v___x_2716_;
goto v_reusejp_2718_;
}
else
{
lean_object* v_reuseFailAlloc_2720_; 
v_reuseFailAlloc_2720_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2720_, 0, v_a_2714_);
v___x_2719_ = v_reuseFailAlloc_2720_;
goto v_reusejp_2718_;
}
v_reusejp_2718_:
{
v___y_2615_ = v___y_2680_;
v___y_2616_ = v___y_2681_;
v___y_2617_ = v___y_2682_;
v___y_2618_ = v___y_2683_;
v___y_2619_ = v___y_2684_;
v___y_2620_ = v___y_2685_;
v___y_2621_ = v___y_2687_;
v___y_2622_ = v___y_2700_;
v___y_2623_ = v___y_2688_;
v___y_2624_ = v___y_2689_;
v___y_2625_ = v___y_2690_;
v___y_2626_ = v___y_2692_;
v___y_2627_ = v___y_2691_;
v___y_2628_ = v___y_2693_;
v___y_2629_ = v___y_2695_;
v___y_2630_ = v___y_2694_;
v___y_2631_ = v___y_2697_;
v___y_2632_ = v___y_2696_;
v___y_2633_ = v___x_2704_;
v___y_2634_ = v___y_2698_;
v___y_2635_ = v___y_2699_;
v_a_2636_ = v___x_2719_;
goto v___jp_2614_;
}
}
}
}
else
{
lean_object* v___x_2722_; lean_object* v___x_2723_; 
v___x_2722_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2680_);
lean_inc_ref(v___y_2681_);
lean_inc(v___y_2699_);
lean_inc_ref(v___y_2697_);
lean_inc(v___y_2685_);
lean_inc_ref(v___y_2692_);
lean_inc(v___y_2684_);
lean_inc_ref(v___y_2690_);
lean_inc(v___y_2694_);
lean_inc(v___y_2698_);
lean_inc_ref(v___y_2683_);
v___x_2723_ = lean_apply_12(v___y_2686_, v___y_2683_, v___y_2698_, v___y_2694_, v___y_2690_, v___y_2684_, v___y_2692_, v___y_2685_, v___y_2697_, v___y_2699_, v___y_2681_, v___y_2680_, lean_box(0));
if (lean_ptr_tag(v___x_2723_) == 0)
{
lean_object* v_a_2724_; lean_object* v___x_2726_; uint8_t v_isShared_2727_; uint8_t v_isSharedCheck_2731_; 
v_a_2724_ = lean_ctor_get(v___x_2723_, 0);
v_isSharedCheck_2731_ = !lean_is_exclusive(v___x_2723_);
if (v_isSharedCheck_2731_ == 0)
{
v___x_2726_ = v___x_2723_;
v_isShared_2727_ = v_isSharedCheck_2731_;
goto v_resetjp_2725_;
}
else
{
lean_inc(v_a_2724_);
lean_dec(v___x_2723_);
v___x_2726_ = lean_box(0);
v_isShared_2727_ = v_isSharedCheck_2731_;
goto v_resetjp_2725_;
}
v_resetjp_2725_:
{
lean_object* v___x_2729_; 
if (v_isShared_2727_ == 0)
{
lean_ctor_set_tag(v___x_2726_, 1);
v___x_2729_ = v___x_2726_;
goto v_reusejp_2728_;
}
else
{
lean_object* v_reuseFailAlloc_2730_; 
v_reuseFailAlloc_2730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2730_, 0, v_a_2724_);
v___x_2729_ = v_reuseFailAlloc_2730_;
goto v_reusejp_2728_;
}
v_reusejp_2728_:
{
v___y_2649_ = v___y_2680_;
v___y_2650_ = v___y_2681_;
v___y_2651_ = v___y_2682_;
v___y_2652_ = v___y_2683_;
v___y_2653_ = v___y_2684_;
v___y_2654_ = v___y_2685_;
v___y_2655_ = v___y_2687_;
v___y_2656_ = v___y_2700_;
v___y_2657_ = v___y_2688_;
v___y_2658_ = v___y_2689_;
v___y_2659_ = v___y_2690_;
v___y_2660_ = v___y_2692_;
v___y_2661_ = v___x_2722_;
v___y_2662_ = v___y_2691_;
v___y_2663_ = v___y_2693_;
v___y_2664_ = v___y_2695_;
v___y_2665_ = v___y_2694_;
v___y_2666_ = v___y_2697_;
v___y_2667_ = v___y_2696_;
v___y_2668_ = v___y_2698_;
v___y_2669_ = v___y_2699_;
v_a_2670_ = v___x_2729_;
goto v___jp_2648_;
}
}
}
else
{
lean_object* v_a_2732_; lean_object* v___x_2734_; uint8_t v_isShared_2735_; uint8_t v_isSharedCheck_2739_; 
v_a_2732_ = lean_ctor_get(v___x_2723_, 0);
v_isSharedCheck_2739_ = !lean_is_exclusive(v___x_2723_);
if (v_isSharedCheck_2739_ == 0)
{
v___x_2734_ = v___x_2723_;
v_isShared_2735_ = v_isSharedCheck_2739_;
goto v_resetjp_2733_;
}
else
{
lean_inc(v_a_2732_);
lean_dec(v___x_2723_);
v___x_2734_ = lean_box(0);
v_isShared_2735_ = v_isSharedCheck_2739_;
goto v_resetjp_2733_;
}
v_resetjp_2733_:
{
lean_object* v___x_2737_; 
if (v_isShared_2735_ == 0)
{
lean_ctor_set_tag(v___x_2734_, 0);
v___x_2737_ = v___x_2734_;
goto v_reusejp_2736_;
}
else
{
lean_object* v_reuseFailAlloc_2738_; 
v_reuseFailAlloc_2738_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2738_, 0, v_a_2732_);
v___x_2737_ = v_reuseFailAlloc_2738_;
goto v_reusejp_2736_;
}
v_reusejp_2736_:
{
v___y_2649_ = v___y_2680_;
v___y_2650_ = v___y_2681_;
v___y_2651_ = v___y_2682_;
v___y_2652_ = v___y_2683_;
v___y_2653_ = v___y_2684_;
v___y_2654_ = v___y_2685_;
v___y_2655_ = v___y_2687_;
v___y_2656_ = v___y_2700_;
v___y_2657_ = v___y_2688_;
v___y_2658_ = v___y_2689_;
v___y_2659_ = v___y_2690_;
v___y_2660_ = v___y_2692_;
v___y_2661_ = v___x_2722_;
v___y_2662_ = v___y_2691_;
v___y_2663_ = v___y_2693_;
v___y_2664_ = v___y_2695_;
v___y_2665_ = v___y_2694_;
v___y_2666_ = v___y_2697_;
v___y_2667_ = v___y_2696_;
v___y_2668_ = v___y_2698_;
v___y_2669_ = v___y_2699_;
v_a_2670_ = v___x_2737_;
goto v___jp_2648_;
}
}
}
}
}
v___jp_2740_:
{
if (lean_ptr_tag(v___y_2753_) == 0)
{
lean_object* v_a_2754_; uint8_t v___x_2755_; uint8_t v___x_2756_; 
v_a_2754_ = lean_ctor_get(v___y_2753_, 0);
lean_inc(v_a_2754_);
lean_dec_ref_known(v___y_2753_, 1);
v___x_2755_ = 1;
v___x_2756_ = lean_unbox(v_a_2754_);
lean_dec(v_a_2754_);
if (v___x_2756_ == 0)
{
uint8_t v_epr_2757_; 
v_epr_2757_ = lean_ctor_get_uint8(v___y_2750_, sizeof(void*)*3 + 12);
if (v_epr_2757_ == 0)
{
uint8_t v_structures_2758_; uint8_t v_fixedInt_2759_; uint8_t v_enums_2760_; 
v_structures_2758_ = lean_ctor_get_uint8(v___y_2750_, sizeof(void*)*3 + 5);
v_fixedInt_2759_ = lean_ctor_get_uint8(v___y_2750_, sizeof(void*)*3 + 6);
v_enums_2760_ = lean_ctor_get_uint8(v___y_2750_, sizeof(void*)*3 + 7);
v___y_2559_ = v___y_2750_;
v_structures_2560_ = v_structures_2758_;
v_fixedInt_2561_ = v_fixedInt_2759_;
v_enums_2562_ = v_enums_2760_;
v___y_2563_ = v___x_2755_;
v___y_2564_ = v___y_2748_;
v___y_2565_ = v___y_2746_;
v___y_2566_ = v___y_2743_;
v___y_2567_ = v___y_2752_;
v___y_2568_ = v___y_2747_;
v___y_2569_ = v___y_2741_;
v___y_2570_ = v___y_2749_;
v___y_2571_ = v___y_2745_;
v___y_2572_ = v___y_2751_;
v___y_2573_ = v___y_2744_;
v___y_2574_ = v___y_2742_;
goto v___jp_2558_;
}
else
{
lean_object* v___x_2761_; lean_object* v_toCold_2762_; lean_object* v_options_2763_; uint8_t v_hasTrace_2764_; 
v___x_2761_ = l_Lean_Meta_Tactic_BVDecide_EPR_eprDetectPass;
v_toCold_2762_ = lean_ctor_get(v___y_2744_, 0);
v_options_2763_ = lean_ctor_get(v_toCold_2762_, 2);
v_hasTrace_2764_ = lean_ctor_get_uint8(v_options_2763_, sizeof(void*)*1);
if (v_hasTrace_2764_ == 0)
{
lean_object* v_run_x27_2765_; lean_object* v___x_2766_; 
v_run_x27_2765_ = lean_ctor_get(v___x_2761_, 1);
lean_inc_ref(v_run_x27_2765_);
lean_inc(v___y_2742_);
lean_inc_ref(v___y_2744_);
lean_inc(v___y_2751_);
lean_inc_ref(v___y_2745_);
lean_inc(v___y_2749_);
lean_inc_ref(v___y_2741_);
lean_inc(v___y_2747_);
lean_inc_ref(v___y_2752_);
lean_inc(v___y_2743_);
lean_inc(v___y_2746_);
lean_inc_ref(v___y_2748_);
v___x_2766_ = lean_apply_12(v_run_x27_2765_, v___y_2748_, v___y_2746_, v___y_2743_, v___y_2752_, v___y_2747_, v___y_2741_, v___y_2749_, v___y_2745_, v___y_2751_, v___y_2744_, v___y_2742_, lean_box(0));
v___y_2593_ = v___y_2742_;
v___y_2594_ = v___y_2744_;
v___y_2595_ = v___y_2748_;
v___y_2596_ = v___y_2747_;
v___y_2597_ = v___y_2749_;
v___y_2598_ = v___y_2750_;
v___y_2599_ = v___y_2752_;
v___y_2600_ = v___x_2755_;
v___y_2601_ = v___y_2741_;
v___y_2602_ = v___y_2743_;
v___y_2603_ = v___y_2745_;
v___y_2604_ = v___y_2746_;
v___y_2605_ = v___y_2751_;
v___y_2606_ = v___x_2766_;
goto v___jp_2592_;
}
else
{
lean_object* v_name_2767_; lean_object* v_run_x27_2768_; lean_object* v_inheritedTraceOptions_2769_; lean_object* v___f_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; uint8_t v___x_2774_; 
v_name_2767_ = lean_ctor_get(v___x_2761_, 0);
v_run_x27_2768_ = lean_ctor_get(v___x_2761_, 1);
v_inheritedTraceOptions_2769_ = lean_ctor_get(v_toCold_2762_, 11);
lean_inc(v_name_2767_);
v___f_2770_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2770_, 0, v_name_2767_);
v___x_2771_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2772_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_2773_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2774_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2769_, v_options_2763_, v___x_2773_);
if (v___x_2774_ == 0)
{
lean_object* v___x_2775_; uint8_t v___x_2776_; 
v___x_2775_ = l_Lean_trace_profiler;
v___x_2776_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2763_, v___x_2775_);
if (v___x_2776_ == 0)
{
lean_object* v___x_2777_; 
lean_dec_ref(v___f_2770_);
lean_inc_ref(v_run_x27_2768_);
lean_inc(v___y_2742_);
lean_inc_ref(v___y_2744_);
lean_inc(v___y_2751_);
lean_inc_ref(v___y_2745_);
lean_inc(v___y_2749_);
lean_inc_ref(v___y_2741_);
lean_inc(v___y_2747_);
lean_inc_ref(v___y_2752_);
lean_inc(v___y_2743_);
lean_inc(v___y_2746_);
lean_inc_ref(v___y_2748_);
v___x_2777_ = lean_apply_12(v_run_x27_2768_, v___y_2748_, v___y_2746_, v___y_2743_, v___y_2752_, v___y_2747_, v___y_2741_, v___y_2749_, v___y_2745_, v___y_2751_, v___y_2744_, v___y_2742_, lean_box(0));
v___y_2593_ = v___y_2742_;
v___y_2594_ = v___y_2744_;
v___y_2595_ = v___y_2748_;
v___y_2596_ = v___y_2747_;
v___y_2597_ = v___y_2749_;
v___y_2598_ = v___y_2750_;
v___y_2599_ = v___y_2752_;
v___y_2600_ = v___x_2755_;
v___y_2601_ = v___y_2741_;
v___y_2602_ = v___y_2743_;
v___y_2603_ = v___y_2745_;
v___y_2604_ = v___y_2746_;
v___y_2605_ = v___y_2751_;
v___y_2606_ = v___x_2777_;
goto v___jp_2592_;
}
else
{
lean_inc_ref(v_run_x27_2768_);
v___y_2680_ = v___y_2742_;
v___y_2681_ = v___y_2744_;
v___y_2682_ = v___f_2770_;
v___y_2683_ = v___y_2748_;
v___y_2684_ = v___y_2747_;
v___y_2685_ = v___y_2749_;
v___y_2686_ = v_run_x27_2768_;
v___y_2687_ = v___x_2772_;
v___y_2688_ = v___y_2750_;
v___y_2689_ = v___x_2755_;
v___y_2690_ = v___y_2752_;
v___y_2691_ = v___x_2771_;
v___y_2692_ = v___y_2741_;
v___y_2693_ = v___x_2774_;
v___y_2694_ = v___y_2743_;
v___y_2695_ = v_options_2763_;
v___y_2696_ = v_hasTrace_2764_;
v___y_2697_ = v___y_2745_;
v___y_2698_ = v___y_2746_;
v___y_2699_ = v___y_2751_;
goto v___jp_2679_;
}
}
else
{
lean_inc_ref(v_run_x27_2768_);
v___y_2680_ = v___y_2742_;
v___y_2681_ = v___y_2744_;
v___y_2682_ = v___f_2770_;
v___y_2683_ = v___y_2748_;
v___y_2684_ = v___y_2747_;
v___y_2685_ = v___y_2749_;
v___y_2686_ = v_run_x27_2768_;
v___y_2687_ = v___x_2772_;
v___y_2688_ = v___y_2750_;
v___y_2689_ = v___x_2755_;
v___y_2690_ = v___y_2752_;
v___y_2691_ = v___x_2771_;
v___y_2692_ = v___y_2741_;
v___y_2693_ = v___x_2774_;
v___y_2694_ = v___y_2743_;
v___y_2695_ = v_options_2763_;
v___y_2696_ = v_hasTrace_2764_;
v___y_2697_ = v___y_2745_;
v___y_2698_ = v___y_2746_;
v___y_2699_ = v___y_2751_;
goto v___jp_2679_;
}
}
}
}
else
{
uint8_t v_tag_2778_; lean_object* v___x_2779_; 
v_tag_2778_ = 0;
v___x_2779_ = lean_box(v___x_2755_);
struct lean_results_1 _res = {v___x_2779_, v_tag_2778_};
return _res;
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2753_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2753_);
lean_dec_ref(v___y_2753_);
return _res;
}
}
v___jp_2780_:
{
lean_object* v___x_2802_; double v___x_2803_; double v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; 
v___x_2802_ = lean_io_get_num_heartbeats();
v___x_2803_ = lean_float_of_nat(v___y_2790_);
lean_dec(v___y_2790_);
v___x_2804_ = lean_float_of_nat(v___x_2802_);
lean_dec(v___x_2802_);
v___x_2805_ = lean_box_float(v___x_2803_);
v___x_2806_ = lean_box_float(v___x_2804_);
v___x_2807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2807_, 0, v___x_2805_);
lean_ctor_set(v___x_2807_, 1, v___x_2806_);
v___x_2808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2808_, 0, v_a_2801_);
lean_ctor_set(v___x_2808_, 1, v___x_2807_);
lean_inc_ref(v___y_2795_);
lean_inc(v___y_2782_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2782_, v___y_2797_, v___y_2795_, v___y_2783_, v___y_2788_, v___y_2793_, v___y_2794_, v___x_2808_, v___y_2785_, v___y_2799_, v___y_2796_, v___y_2791_, v___y_2786_, v___y_2792_, v___y_2787_, v___y_2798_, v___y_2800_, v___y_2784_, v___y_2781_);
v___x_2809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2809_, 0, _res.v0);
}
v___y_2741_ = v___y_2792_;
v___y_2742_ = v___y_2781_;
v___y_2743_ = v___y_2796_;
v___y_2744_ = v___y_2784_;
v___y_2745_ = v___y_2798_;
v___y_2746_ = v___y_2799_;
v___y_2747_ = v___y_2786_;
v___y_2748_ = v___y_2785_;
v___y_2749_ = v___y_2787_;
v___y_2750_ = v___y_2789_;
v___y_2751_ = v___y_2800_;
v___y_2752_ = v___y_2791_;
v___y_2753_ = v___x_2809_;
goto v___jp_2740_;
}
v___jp_2810_:
{
lean_object* v___x_2832_; double v___x_2833_; double v___x_2834_; double v___x_2835_; double v___x_2836_; double v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; 
v___x_2832_ = lean_io_mono_nanos_now();
v___x_2833_ = lean_float_of_nat(v___y_2815_);
lean_dec(v___y_2815_);
v___x_2834_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2835_ = lean_float_div(v___x_2833_, v___x_2834_);
v___x_2836_ = lean_float_of_nat(v___x_2832_);
lean_dec(v___x_2832_);
v___x_2837_ = lean_float_div(v___x_2836_, v___x_2834_);
v___x_2838_ = lean_box_float(v___x_2835_);
v___x_2839_ = lean_box_float(v___x_2837_);
v___x_2840_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2840_, 0, v___x_2838_);
lean_ctor_set(v___x_2840_, 1, v___x_2839_);
v___x_2841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2841_, 0, v_a_2831_);
lean_ctor_set(v___x_2841_, 1, v___x_2840_);
lean_inc_ref(v___y_2825_);
lean_inc(v___y_2812_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2812_, v___y_2827_, v___y_2825_, v___y_2813_, v___y_2819_, v___y_2823_, v___y_2824_, v___x_2841_, v___y_2816_, v___y_2829_, v___y_2826_, v___y_2821_, v___y_2817_, v___y_2822_, v___y_2818_, v___y_2828_, v___y_2830_, v___y_2814_, v___y_2811_);
v___x_2842_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2842_, 0, _res.v0);
}
v___y_2741_ = v___y_2822_;
v___y_2742_ = v___y_2811_;
v___y_2743_ = v___y_2826_;
v___y_2744_ = v___y_2814_;
v___y_2745_ = v___y_2828_;
v___y_2746_ = v___y_2829_;
v___y_2747_ = v___y_2817_;
v___y_2748_ = v___y_2816_;
v___y_2749_ = v___y_2818_;
v___y_2750_ = v___y_2820_;
v___y_2751_ = v___y_2830_;
v___y_2752_ = v___y_2821_;
v___y_2753_ = v___x_2842_;
goto v___jp_2740_;
}
v___jp_2843_:
{
lean_object* v___y_2863_; uint8_t v___y_2864_; lean_object* v___x_2865_; uint8_t v___x_2866_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2845_);
v___y_2863_ = _res.v0;
v___y_2864_ = _res.v1;
}
v___x_2865_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2866_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2846_, v___x_2865_);
if (v___x_2866_ == 0)
{
lean_object* v___x_2867_; lean_object* v___x_2868_; 
v___x_2867_ = lean_io_mono_nanos_now();
lean_inc(v___y_2845_);
lean_inc_ref(v___y_2848_);
lean_inc(v___y_2862_);
lean_inc_ref(v___y_2860_);
lean_inc(v___y_2851_);
lean_inc_ref(v___y_2855_);
lean_inc(v___y_2850_);
lean_inc_ref(v___y_2854_);
lean_inc(v___y_2858_);
lean_inc(v___y_2861_);
lean_inc_ref(v___y_2849_);
v___x_2868_ = lean_apply_12(v___y_2844_, v___y_2849_, v___y_2861_, v___y_2858_, v___y_2854_, v___y_2850_, v___y_2855_, v___y_2851_, v___y_2860_, v___y_2862_, v___y_2848_, v___y_2845_, lean_box(0));
if (lean_ptr_tag(v___x_2868_) == 0)
{
lean_object* v_a_2869_; lean_object* v___x_2871_; uint8_t v_isShared_2872_; uint8_t v_isSharedCheck_2876_; 
v_a_2869_ = lean_ctor_get(v___x_2868_, 0);
v_isSharedCheck_2876_ = !lean_is_exclusive(v___x_2868_);
if (v_isSharedCheck_2876_ == 0)
{
v___x_2871_ = v___x_2868_;
v_isShared_2872_ = v_isSharedCheck_2876_;
goto v_resetjp_2870_;
}
else
{
lean_inc(v_a_2869_);
lean_dec(v___x_2868_);
v___x_2871_ = lean_box(0);
v_isShared_2872_ = v_isSharedCheck_2876_;
goto v_resetjp_2870_;
}
v_resetjp_2870_:
{
lean_object* v___x_2874_; 
if (v_isShared_2872_ == 0)
{
lean_ctor_set_tag(v___x_2871_, 1);
v___x_2874_ = v___x_2871_;
goto v_reusejp_2873_;
}
else
{
lean_object* v_reuseFailAlloc_2875_; 
v_reuseFailAlloc_2875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2875_, 0, v_a_2869_);
v___x_2874_ = v_reuseFailAlloc_2875_;
goto v_reusejp_2873_;
}
v_reusejp_2873_:
{
v___y_2811_ = v___y_2845_;
v___y_2812_ = v___y_2847_;
v___y_2813_ = v___y_2846_;
v___y_2814_ = v___y_2848_;
v___y_2815_ = v___x_2867_;
v___y_2816_ = v___y_2849_;
v___y_2817_ = v___y_2850_;
v___y_2818_ = v___y_2851_;
v___y_2819_ = v___y_2852_;
v___y_2820_ = v___y_2853_;
v___y_2821_ = v___y_2854_;
v___y_2822_ = v___y_2855_;
v___y_2823_ = v___y_2863_;
v___y_2824_ = v___y_2856_;
v___y_2825_ = v___y_2857_;
v___y_2826_ = v___y_2858_;
v___y_2827_ = v___y_2859_;
v___y_2828_ = v___y_2860_;
v___y_2829_ = v___y_2861_;
v___y_2830_ = v___y_2862_;
v_a_2831_ = v___x_2874_;
goto v___jp_2810_;
}
}
}
else
{
lean_object* v_a_2877_; lean_object* v___x_2879_; uint8_t v_isShared_2880_; uint8_t v_isSharedCheck_2884_; 
v_a_2877_ = lean_ctor_get(v___x_2868_, 0);
v_isSharedCheck_2884_ = !lean_is_exclusive(v___x_2868_);
if (v_isSharedCheck_2884_ == 0)
{
v___x_2879_ = v___x_2868_;
v_isShared_2880_ = v_isSharedCheck_2884_;
goto v_resetjp_2878_;
}
else
{
lean_inc(v_a_2877_);
lean_dec(v___x_2868_);
v___x_2879_ = lean_box(0);
v_isShared_2880_ = v_isSharedCheck_2884_;
goto v_resetjp_2878_;
}
v_resetjp_2878_:
{
lean_object* v___x_2882_; 
if (v_isShared_2880_ == 0)
{
lean_ctor_set_tag(v___x_2879_, 0);
v___x_2882_ = v___x_2879_;
goto v_reusejp_2881_;
}
else
{
lean_object* v_reuseFailAlloc_2883_; 
v_reuseFailAlloc_2883_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2883_, 0, v_a_2877_);
v___x_2882_ = v_reuseFailAlloc_2883_;
goto v_reusejp_2881_;
}
v_reusejp_2881_:
{
v___y_2811_ = v___y_2845_;
v___y_2812_ = v___y_2847_;
v___y_2813_ = v___y_2846_;
v___y_2814_ = v___y_2848_;
v___y_2815_ = v___x_2867_;
v___y_2816_ = v___y_2849_;
v___y_2817_ = v___y_2850_;
v___y_2818_ = v___y_2851_;
v___y_2819_ = v___y_2852_;
v___y_2820_ = v___y_2853_;
v___y_2821_ = v___y_2854_;
v___y_2822_ = v___y_2855_;
v___y_2823_ = v___y_2863_;
v___y_2824_ = v___y_2856_;
v___y_2825_ = v___y_2857_;
v___y_2826_ = v___y_2858_;
v___y_2827_ = v___y_2859_;
v___y_2828_ = v___y_2860_;
v___y_2829_ = v___y_2861_;
v___y_2830_ = v___y_2862_;
v_a_2831_ = v___x_2882_;
goto v___jp_2810_;
}
}
}
}
else
{
lean_object* v___x_2885_; lean_object* v___x_2886_; 
v___x_2885_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2845_);
lean_inc_ref(v___y_2848_);
lean_inc(v___y_2862_);
lean_inc_ref(v___y_2860_);
lean_inc(v___y_2851_);
lean_inc_ref(v___y_2855_);
lean_inc(v___y_2850_);
lean_inc_ref(v___y_2854_);
lean_inc(v___y_2858_);
lean_inc(v___y_2861_);
lean_inc_ref(v___y_2849_);
v___x_2886_ = lean_apply_12(v___y_2844_, v___y_2849_, v___y_2861_, v___y_2858_, v___y_2854_, v___y_2850_, v___y_2855_, v___y_2851_, v___y_2860_, v___y_2862_, v___y_2848_, v___y_2845_, lean_box(0));
if (lean_ptr_tag(v___x_2886_) == 0)
{
lean_object* v_a_2887_; lean_object* v___x_2889_; uint8_t v_isShared_2890_; uint8_t v_isSharedCheck_2894_; 
v_a_2887_ = lean_ctor_get(v___x_2886_, 0);
v_isSharedCheck_2894_ = !lean_is_exclusive(v___x_2886_);
if (v_isSharedCheck_2894_ == 0)
{
v___x_2889_ = v___x_2886_;
v_isShared_2890_ = v_isSharedCheck_2894_;
goto v_resetjp_2888_;
}
else
{
lean_inc(v_a_2887_);
lean_dec(v___x_2886_);
v___x_2889_ = lean_box(0);
v_isShared_2890_ = v_isSharedCheck_2894_;
goto v_resetjp_2888_;
}
v_resetjp_2888_:
{
lean_object* v___x_2892_; 
if (v_isShared_2890_ == 0)
{
lean_ctor_set_tag(v___x_2889_, 1);
v___x_2892_ = v___x_2889_;
goto v_reusejp_2891_;
}
else
{
lean_object* v_reuseFailAlloc_2893_; 
v_reuseFailAlloc_2893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2893_, 0, v_a_2887_);
v___x_2892_ = v_reuseFailAlloc_2893_;
goto v_reusejp_2891_;
}
v_reusejp_2891_:
{
v___y_2781_ = v___y_2845_;
v___y_2782_ = v___y_2847_;
v___y_2783_ = v___y_2846_;
v___y_2784_ = v___y_2848_;
v___y_2785_ = v___y_2849_;
v___y_2786_ = v___y_2850_;
v___y_2787_ = v___y_2851_;
v___y_2788_ = v___y_2852_;
v___y_2789_ = v___y_2853_;
v___y_2790_ = v___x_2885_;
v___y_2791_ = v___y_2854_;
v___y_2792_ = v___y_2855_;
v___y_2793_ = v___y_2863_;
v___y_2794_ = v___y_2856_;
v___y_2795_ = v___y_2857_;
v___y_2796_ = v___y_2858_;
v___y_2797_ = v___y_2859_;
v___y_2798_ = v___y_2860_;
v___y_2799_ = v___y_2861_;
v___y_2800_ = v___y_2862_;
v_a_2801_ = v___x_2892_;
goto v___jp_2780_;
}
}
}
else
{
lean_object* v_a_2895_; lean_object* v___x_2897_; uint8_t v_isShared_2898_; uint8_t v_isSharedCheck_2902_; 
v_a_2895_ = lean_ctor_get(v___x_2886_, 0);
v_isSharedCheck_2902_ = !lean_is_exclusive(v___x_2886_);
if (v_isSharedCheck_2902_ == 0)
{
v___x_2897_ = v___x_2886_;
v_isShared_2898_ = v_isSharedCheck_2902_;
goto v_resetjp_2896_;
}
else
{
lean_inc(v_a_2895_);
lean_dec(v___x_2886_);
v___x_2897_ = lean_box(0);
v_isShared_2898_ = v_isSharedCheck_2902_;
goto v_resetjp_2896_;
}
v_resetjp_2896_:
{
lean_object* v___x_2900_; 
if (v_isShared_2898_ == 0)
{
lean_ctor_set_tag(v___x_2897_, 0);
v___x_2900_ = v___x_2897_;
goto v_reusejp_2899_;
}
else
{
lean_object* v_reuseFailAlloc_2901_; 
v_reuseFailAlloc_2901_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2901_, 0, v_a_2895_);
v___x_2900_ = v_reuseFailAlloc_2901_;
goto v_reusejp_2899_;
}
v_reusejp_2899_:
{
v___y_2781_ = v___y_2845_;
v___y_2782_ = v___y_2847_;
v___y_2783_ = v___y_2846_;
v___y_2784_ = v___y_2848_;
v___y_2785_ = v___y_2849_;
v___y_2786_ = v___y_2850_;
v___y_2787_ = v___y_2851_;
v___y_2788_ = v___y_2852_;
v___y_2789_ = v___y_2853_;
v___y_2790_ = v___x_2885_;
v___y_2791_ = v___y_2854_;
v___y_2792_ = v___y_2855_;
v___y_2793_ = v___y_2863_;
v___y_2794_ = v___y_2856_;
v___y_2795_ = v___y_2857_;
v___y_2796_ = v___y_2858_;
v___y_2797_ = v___y_2859_;
v___y_2798_ = v___y_2860_;
v___y_2799_ = v___y_2861_;
v___y_2800_ = v___y_2862_;
v_a_2801_ = v___x_2900_;
goto v___jp_2780_;
}
}
}
}
}
v___jp_2903_:
{
lean_object* v___x_2916_; lean_object* v_toCold_2917_; lean_object* v_options_2918_; uint8_t v_hasTrace_2919_; 
v___x_2916_ = l_Lean_Meta_Tactic_BVDecide_Normalize_reductionPass;
v_toCold_2917_ = lean_ctor_get(v___y_2914_, 0);
v_options_2918_ = lean_ctor_get(v_toCold_2917_, 2);
v_hasTrace_2919_ = lean_ctor_get_uint8(v_options_2918_, sizeof(void*)*1);
if (v_hasTrace_2919_ == 0)
{
lean_object* v_run_x27_2920_; lean_object* v___x_2921_; 
v_run_x27_2920_ = lean_ctor_get(v___x_2916_, 1);
lean_inc_ref(v_run_x27_2920_);
lean_inc(v___y_2915_);
lean_inc_ref(v___y_2914_);
lean_inc(v___y_2913_);
lean_inc_ref(v___y_2912_);
lean_inc(v___y_2911_);
lean_inc_ref(v___y_2910_);
lean_inc(v___y_2909_);
lean_inc_ref(v___y_2908_);
lean_inc(v___y_2907_);
lean_inc(v___y_2906_);
lean_inc_ref(v___y_2905_);
v___x_2921_ = lean_apply_12(v_run_x27_2920_, v___y_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_, v___y_2915_, lean_box(0));
v___y_2741_ = v___y_2910_;
v___y_2742_ = v___y_2915_;
v___y_2743_ = v___y_2907_;
v___y_2744_ = v___y_2914_;
v___y_2745_ = v___y_2912_;
v___y_2746_ = v___y_2906_;
v___y_2747_ = v___y_2909_;
v___y_2748_ = v___y_2905_;
v___y_2749_ = v___y_2911_;
v___y_2750_ = v___y_2904_;
v___y_2751_ = v___y_2913_;
v___y_2752_ = v___y_2908_;
v___y_2753_ = v___x_2921_;
goto v___jp_2740_;
}
else
{
lean_object* v_name_2922_; lean_object* v_run_x27_2923_; lean_object* v_inheritedTraceOptions_2924_; lean_object* v___f_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; uint8_t v___x_2929_; 
v_name_2922_ = lean_ctor_get(v___x_2916_, 0);
v_run_x27_2923_ = lean_ctor_get(v___x_2916_, 1);
v_inheritedTraceOptions_2924_ = lean_ctor_get(v_toCold_2917_, 11);
lean_inc(v_name_2922_);
v___f_2925_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2925_, 0, v_name_2922_);
v___x_2926_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2927_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_2928_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2929_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2924_, v_options_2918_, v___x_2928_);
if (v___x_2929_ == 0)
{
lean_object* v___x_2930_; uint8_t v___x_2931_; 
v___x_2930_ = l_Lean_trace_profiler;
v___x_2931_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2918_, v___x_2930_);
if (v___x_2931_ == 0)
{
lean_object* v___x_2932_; 
lean_dec_ref(v___f_2925_);
lean_inc_ref(v_run_x27_2923_);
lean_inc(v___y_2915_);
lean_inc_ref(v___y_2914_);
lean_inc(v___y_2913_);
lean_inc_ref(v___y_2912_);
lean_inc(v___y_2911_);
lean_inc_ref(v___y_2910_);
lean_inc(v___y_2909_);
lean_inc_ref(v___y_2908_);
lean_inc(v___y_2907_);
lean_inc(v___y_2906_);
lean_inc_ref(v___y_2905_);
v___x_2932_ = lean_apply_12(v_run_x27_2923_, v___y_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_, v___y_2915_, lean_box(0));
v___y_2741_ = v___y_2910_;
v___y_2742_ = v___y_2915_;
v___y_2743_ = v___y_2907_;
v___y_2744_ = v___y_2914_;
v___y_2745_ = v___y_2912_;
v___y_2746_ = v___y_2906_;
v___y_2747_ = v___y_2909_;
v___y_2748_ = v___y_2905_;
v___y_2749_ = v___y_2911_;
v___y_2750_ = v___y_2904_;
v___y_2751_ = v___y_2913_;
v___y_2752_ = v___y_2908_;
v___y_2753_ = v___x_2932_;
goto v___jp_2740_;
}
else
{
lean_inc_ref(v_run_x27_2923_);
v___y_2844_ = v_run_x27_2923_;
v___y_2845_ = v___y_2915_;
v___y_2846_ = v_options_2918_;
v___y_2847_ = v___x_2926_;
v___y_2848_ = v___y_2914_;
v___y_2849_ = v___y_2905_;
v___y_2850_ = v___y_2909_;
v___y_2851_ = v___y_2911_;
v___y_2852_ = v___x_2929_;
v___y_2853_ = v___y_2904_;
v___y_2854_ = v___y_2908_;
v___y_2855_ = v___y_2910_;
v___y_2856_ = v___f_2925_;
v___y_2857_ = v___x_2927_;
v___y_2858_ = v___y_2907_;
v___y_2859_ = v_hasTrace_2919_;
v___y_2860_ = v___y_2912_;
v___y_2861_ = v___y_2906_;
v___y_2862_ = v___y_2913_;
goto v___jp_2843_;
}
}
else
{
lean_inc_ref(v_run_x27_2923_);
v___y_2844_ = v_run_x27_2923_;
v___y_2845_ = v___y_2915_;
v___y_2846_ = v_options_2918_;
v___y_2847_ = v___x_2926_;
v___y_2848_ = v___y_2914_;
v___y_2849_ = v___y_2905_;
v___y_2850_ = v___y_2909_;
v___y_2851_ = v___y_2911_;
v___y_2852_ = v___x_2929_;
v___y_2853_ = v___y_2904_;
v___y_2854_ = v___y_2908_;
v___y_2855_ = v___y_2910_;
v___y_2856_ = v___f_2925_;
v___y_2857_ = v___x_2927_;
v___y_2858_ = v___y_2907_;
v___y_2859_ = v_hasTrace_2919_;
v___y_2860_ = v___y_2912_;
v___y_2861_ = v___y_2906_;
v___y_2862_ = v___y_2913_;
goto v___jp_2843_;
}
}
}
v___jp_2933_:
{
if (lean_ptr_tag(v___y_2947_) == 0)
{
lean_object* v_a_2948_; uint8_t v___x_2949_; 
v_a_2948_ = lean_ctor_get(v___y_2947_, 0);
lean_inc(v_a_2948_);
lean_dec_ref_known(v___y_2947_, 1);
v___x_2949_ = lean_unbox(v_a_2948_);
lean_dec(v_a_2948_);
if (v___x_2949_ == 0)
{
v___y_2904_ = v___y_2939_;
v___y_2905_ = v___y_2943_;
v___y_2906_ = v___y_2936_;
v___y_2907_ = v___y_2937_;
v___y_2908_ = v___y_2944_;
v___y_2909_ = v___y_2945_;
v___y_2910_ = v___y_2940_;
v___y_2911_ = v___y_2941_;
v___y_2912_ = v___y_2942_;
v___y_2913_ = v___y_2938_;
v___y_2914_ = v___y_2934_;
v___y_2915_ = v___y_2935_;
goto v___jp_2903_;
}
else
{
uint8_t v_tag_2950_; lean_object* v___x_2951_; 
v_tag_2950_ = 0;
v___x_2951_ = lean_box(v___y_2946_);
struct lean_results_1 _res = {v___x_2951_, v_tag_2950_};
return _res;
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2947_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2947_);
lean_dec_ref(v___y_2947_);
return _res;
}
}
v___jp_2952_:
{
lean_object* v___x_2975_; double v___x_2976_; double v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; 
v___x_2975_ = lean_io_get_num_heartbeats();
v___x_2976_ = lean_float_of_nat(v___y_2973_);
lean_dec(v___y_2973_);
v___x_2977_ = lean_float_of_nat(v___x_2975_);
lean_dec(v___x_2975_);
v___x_2978_ = lean_box_float(v___x_2976_);
v___x_2979_ = lean_box_float(v___x_2977_);
v___x_2980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2980_, 0, v___x_2978_);
lean_ctor_set(v___x_2980_, 1, v___x_2979_);
v___x_2981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2981_, 0, v_a_2974_);
lean_ctor_set(v___x_2981_, 1, v___x_2980_);
lean_inc_ref(v___y_2969_);
lean_inc(v___y_2970_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2970_, v___y_2958_, v___y_2969_, v___y_2957_, v___y_2971_, v___y_2961_, v___y_2963_, v___x_2981_, v___y_2966_, v___y_2955_, v___y_2956_, v___y_2967_, v___y_2968_, v___y_2962_, v___y_2965_, v___y_2964_, v___y_2959_, v___y_2953_, v___y_2954_);
v___x_2982_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2982_, 0, _res.v0);
}
v___y_2934_ = v___y_2953_;
v___y_2935_ = v___y_2954_;
v___y_2936_ = v___y_2955_;
v___y_2937_ = v___y_2956_;
v___y_2938_ = v___y_2959_;
v___y_2939_ = v___y_2960_;
v___y_2940_ = v___y_2962_;
v___y_2941_ = v___y_2965_;
v___y_2942_ = v___y_2964_;
v___y_2943_ = v___y_2966_;
v___y_2944_ = v___y_2967_;
v___y_2945_ = v___y_2968_;
v___y_2946_ = v___y_2972_;
v___y_2947_ = v___x_2982_;
goto v___jp_2933_;
}
v___jp_2983_:
{
lean_object* v___x_3006_; double v___x_3007_; double v___x_3008_; double v___x_3009_; double v___x_3010_; double v___x_3011_; lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; 
v___x_3006_ = lean_io_mono_nanos_now();
v___x_3007_ = lean_float_of_nat(v___y_2992_);
lean_dec(v___y_2992_);
v___x_3008_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3009_ = lean_float_div(v___x_3007_, v___x_3008_);
v___x_3010_ = lean_float_of_nat(v___x_3006_);
lean_dec(v___x_3006_);
v___x_3011_ = lean_float_div(v___x_3010_, v___x_3008_);
v___x_3012_ = lean_box_float(v___x_3009_);
v___x_3013_ = lean_box_float(v___x_3011_);
v___x_3014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3014_, 0, v___x_3012_);
lean_ctor_set(v___x_3014_, 1, v___x_3013_);
v___x_3015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3015_, 0, v_a_3005_);
lean_ctor_set(v___x_3015_, 1, v___x_3014_);
lean_inc_ref(v___y_3001_);
lean_inc(v___y_3002_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_3002_, v___y_2989_, v___y_3001_, v___y_2988_, v___y_3003_, v___y_2993_, v___y_2995_, v___x_3015_, v___y_2998_, v___y_2986_, v___y_2987_, v___y_2999_, v___y_3000_, v___y_2994_, v___y_2997_, v___y_2996_, v___y_2990_, v___y_2984_, v___y_2985_);
v___x_3016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3016_, 0, _res.v0);
}
v___y_2934_ = v___y_2984_;
v___y_2935_ = v___y_2985_;
v___y_2936_ = v___y_2986_;
v___y_2937_ = v___y_2987_;
v___y_2938_ = v___y_2990_;
v___y_2939_ = v___y_2991_;
v___y_2940_ = v___y_2994_;
v___y_2941_ = v___y_2997_;
v___y_2942_ = v___y_2996_;
v___y_2943_ = v___y_2998_;
v___y_2944_ = v___y_2999_;
v___y_2945_ = v___y_3000_;
v___y_2946_ = v___y_3004_;
v___y_2947_ = v___x_3016_;
goto v___jp_2933_;
}
v___jp_3017_:
{
lean_object* v___y_3038_; uint8_t v___y_3039_; lean_object* v___x_3040_; uint8_t v___x_3041_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_3019_);
v___y_3038_ = _res.v0;
v___y_3039_ = _res.v1;
}
v___x_3040_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3041_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_3022_, v___x_3040_);
if (v___x_3041_ == 0)
{
lean_object* v___x_3042_; lean_object* v___x_3043_; 
v___x_3042_ = lean_io_mono_nanos_now();
lean_inc(v___y_3019_);
lean_inc_ref(v___y_3018_);
lean_inc(v___y_3024_);
lean_inc_ref(v___y_3028_);
lean_inc(v___y_3029_);
lean_inc_ref(v___y_3026_);
lean_inc(v___y_3032_);
lean_inc_ref(v___y_3031_);
lean_inc(v___y_3021_);
lean_inc(v___y_3020_);
lean_inc_ref(v___y_3030_);
v___x_3043_ = lean_apply_12(v___y_3036_, v___y_3030_, v___y_3020_, v___y_3021_, v___y_3031_, v___y_3032_, v___y_3026_, v___y_3029_, v___y_3028_, v___y_3024_, v___y_3018_, v___y_3019_, lean_box(0));
if (lean_ptr_tag(v___x_3043_) == 0)
{
lean_object* v_a_3044_; lean_object* v___x_3046_; uint8_t v_isShared_3047_; uint8_t v_isSharedCheck_3051_; 
v_a_3044_ = lean_ctor_get(v___x_3043_, 0);
v_isSharedCheck_3051_ = !lean_is_exclusive(v___x_3043_);
if (v_isSharedCheck_3051_ == 0)
{
v___x_3046_ = v___x_3043_;
v_isShared_3047_ = v_isSharedCheck_3051_;
goto v_resetjp_3045_;
}
else
{
lean_inc(v_a_3044_);
lean_dec(v___x_3043_);
v___x_3046_ = lean_box(0);
v_isShared_3047_ = v_isSharedCheck_3051_;
goto v_resetjp_3045_;
}
v_resetjp_3045_:
{
lean_object* v___x_3049_; 
if (v_isShared_3047_ == 0)
{
lean_ctor_set_tag(v___x_3046_, 1);
v___x_3049_ = v___x_3046_;
goto v_reusejp_3048_;
}
else
{
lean_object* v_reuseFailAlloc_3050_; 
v_reuseFailAlloc_3050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3050_, 0, v_a_3044_);
v___x_3049_ = v_reuseFailAlloc_3050_;
goto v_reusejp_3048_;
}
v_reusejp_3048_:
{
v___y_2984_ = v___y_3018_;
v___y_2985_ = v___y_3019_;
v___y_2986_ = v___y_3020_;
v___y_2987_ = v___y_3021_;
v___y_2988_ = v___y_3022_;
v___y_2989_ = v___y_3023_;
v___y_2990_ = v___y_3024_;
v___y_2991_ = v___y_3025_;
v___y_2992_ = v___x_3042_;
v___y_2993_ = v___y_3038_;
v___y_2994_ = v___y_3026_;
v___y_2995_ = v___y_3027_;
v___y_2996_ = v___y_3028_;
v___y_2997_ = v___y_3029_;
v___y_2998_ = v___y_3030_;
v___y_2999_ = v___y_3031_;
v___y_3000_ = v___y_3032_;
v___y_3001_ = v___y_3033_;
v___y_3002_ = v___y_3035_;
v___y_3003_ = v___y_3034_;
v___y_3004_ = v___y_3037_;
v_a_3005_ = v___x_3049_;
goto v___jp_2983_;
}
}
}
else
{
lean_object* v_a_3052_; lean_object* v___x_3054_; uint8_t v_isShared_3055_; uint8_t v_isSharedCheck_3059_; 
v_a_3052_ = lean_ctor_get(v___x_3043_, 0);
v_isSharedCheck_3059_ = !lean_is_exclusive(v___x_3043_);
if (v_isSharedCheck_3059_ == 0)
{
v___x_3054_ = v___x_3043_;
v_isShared_3055_ = v_isSharedCheck_3059_;
goto v_resetjp_3053_;
}
else
{
lean_inc(v_a_3052_);
lean_dec(v___x_3043_);
v___x_3054_ = lean_box(0);
v_isShared_3055_ = v_isSharedCheck_3059_;
goto v_resetjp_3053_;
}
v_resetjp_3053_:
{
lean_object* v___x_3057_; 
if (v_isShared_3055_ == 0)
{
lean_ctor_set_tag(v___x_3054_, 0);
v___x_3057_ = v___x_3054_;
goto v_reusejp_3056_;
}
else
{
lean_object* v_reuseFailAlloc_3058_; 
v_reuseFailAlloc_3058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3058_, 0, v_a_3052_);
v___x_3057_ = v_reuseFailAlloc_3058_;
goto v_reusejp_3056_;
}
v_reusejp_3056_:
{
v___y_2984_ = v___y_3018_;
v___y_2985_ = v___y_3019_;
v___y_2986_ = v___y_3020_;
v___y_2987_ = v___y_3021_;
v___y_2988_ = v___y_3022_;
v___y_2989_ = v___y_3023_;
v___y_2990_ = v___y_3024_;
v___y_2991_ = v___y_3025_;
v___y_2992_ = v___x_3042_;
v___y_2993_ = v___y_3038_;
v___y_2994_ = v___y_3026_;
v___y_2995_ = v___y_3027_;
v___y_2996_ = v___y_3028_;
v___y_2997_ = v___y_3029_;
v___y_2998_ = v___y_3030_;
v___y_2999_ = v___y_3031_;
v___y_3000_ = v___y_3032_;
v___y_3001_ = v___y_3033_;
v___y_3002_ = v___y_3035_;
v___y_3003_ = v___y_3034_;
v___y_3004_ = v___y_3037_;
v_a_3005_ = v___x_3057_;
goto v___jp_2983_;
}
}
}
}
else
{
lean_object* v___x_3060_; lean_object* v___x_3061_; 
v___x_3060_ = lean_io_get_num_heartbeats();
lean_inc(v___y_3019_);
lean_inc_ref(v___y_3018_);
lean_inc(v___y_3024_);
lean_inc_ref(v___y_3028_);
lean_inc(v___y_3029_);
lean_inc_ref(v___y_3026_);
lean_inc(v___y_3032_);
lean_inc_ref(v___y_3031_);
lean_inc(v___y_3021_);
lean_inc(v___y_3020_);
lean_inc_ref(v___y_3030_);
v___x_3061_ = lean_apply_12(v___y_3036_, v___y_3030_, v___y_3020_, v___y_3021_, v___y_3031_, v___y_3032_, v___y_3026_, v___y_3029_, v___y_3028_, v___y_3024_, v___y_3018_, v___y_3019_, lean_box(0));
if (lean_ptr_tag(v___x_3061_) == 0)
{
lean_object* v_a_3062_; lean_object* v___x_3064_; uint8_t v_isShared_3065_; uint8_t v_isSharedCheck_3069_; 
v_a_3062_ = lean_ctor_get(v___x_3061_, 0);
v_isSharedCheck_3069_ = !lean_is_exclusive(v___x_3061_);
if (v_isSharedCheck_3069_ == 0)
{
v___x_3064_ = v___x_3061_;
v_isShared_3065_ = v_isSharedCheck_3069_;
goto v_resetjp_3063_;
}
else
{
lean_inc(v_a_3062_);
lean_dec(v___x_3061_);
v___x_3064_ = lean_box(0);
v_isShared_3065_ = v_isSharedCheck_3069_;
goto v_resetjp_3063_;
}
v_resetjp_3063_:
{
lean_object* v___x_3067_; 
if (v_isShared_3065_ == 0)
{
lean_ctor_set_tag(v___x_3064_, 1);
v___x_3067_ = v___x_3064_;
goto v_reusejp_3066_;
}
else
{
lean_object* v_reuseFailAlloc_3068_; 
v_reuseFailAlloc_3068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3068_, 0, v_a_3062_);
v___x_3067_ = v_reuseFailAlloc_3068_;
goto v_reusejp_3066_;
}
v_reusejp_3066_:
{
v___y_2953_ = v___y_3018_;
v___y_2954_ = v___y_3019_;
v___y_2955_ = v___y_3020_;
v___y_2956_ = v___y_3021_;
v___y_2957_ = v___y_3022_;
v___y_2958_ = v___y_3023_;
v___y_2959_ = v___y_3024_;
v___y_2960_ = v___y_3025_;
v___y_2961_ = v___y_3038_;
v___y_2962_ = v___y_3026_;
v___y_2963_ = v___y_3027_;
v___y_2964_ = v___y_3028_;
v___y_2965_ = v___y_3029_;
v___y_2966_ = v___y_3030_;
v___y_2967_ = v___y_3031_;
v___y_2968_ = v___y_3032_;
v___y_2969_ = v___y_3033_;
v___y_2970_ = v___y_3035_;
v___y_2971_ = v___y_3034_;
v___y_2972_ = v___y_3037_;
v___y_2973_ = v___x_3060_;
v_a_2974_ = v___x_3067_;
goto v___jp_2952_;
}
}
}
else
{
lean_object* v_a_3070_; lean_object* v___x_3072_; uint8_t v_isShared_3073_; uint8_t v_isSharedCheck_3077_; 
v_a_3070_ = lean_ctor_get(v___x_3061_, 0);
v_isSharedCheck_3077_ = !lean_is_exclusive(v___x_3061_);
if (v_isSharedCheck_3077_ == 0)
{
v___x_3072_ = v___x_3061_;
v_isShared_3073_ = v_isSharedCheck_3077_;
goto v_resetjp_3071_;
}
else
{
lean_inc(v_a_3070_);
lean_dec(v___x_3061_);
v___x_3072_ = lean_box(0);
v_isShared_3073_ = v_isSharedCheck_3077_;
goto v_resetjp_3071_;
}
v_resetjp_3071_:
{
lean_object* v___x_3075_; 
if (v_isShared_3073_ == 0)
{
lean_ctor_set_tag(v___x_3072_, 0);
v___x_3075_ = v___x_3072_;
goto v_reusejp_3074_;
}
else
{
lean_object* v_reuseFailAlloc_3076_; 
v_reuseFailAlloc_3076_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3076_, 0, v_a_3070_);
v___x_3075_ = v_reuseFailAlloc_3076_;
goto v_reusejp_3074_;
}
v_reusejp_3074_:
{
v___y_2953_ = v___y_3018_;
v___y_2954_ = v___y_3019_;
v___y_2955_ = v___y_3020_;
v___y_2956_ = v___y_3021_;
v___y_2957_ = v___y_3022_;
v___y_2958_ = v___y_3023_;
v___y_2959_ = v___y_3024_;
v___y_2960_ = v___y_3025_;
v___y_2961_ = v___y_3038_;
v___y_2962_ = v___y_3026_;
v___y_2963_ = v___y_3027_;
v___y_2964_ = v___y_3028_;
v___y_2965_ = v___y_3029_;
v___y_2966_ = v___y_3030_;
v___y_2967_ = v___y_3031_;
v___y_2968_ = v___y_3032_;
v___y_2969_ = v___y_3033_;
v___y_2970_ = v___y_3035_;
v___y_2971_ = v___y_3034_;
v___y_2972_ = v___y_3037_;
v___y_2973_ = v___x_3060_;
v_a_2974_ = v___x_3075_;
goto v___jp_2952_;
}
}
}
}
}
v___jp_3078_:
{
lean_object* v___x_3091_; lean_object* v_toCold_3092_; lean_object* v_options_3093_; lean_object* v_name_3094_; lean_object* v_run_x27_3095_; lean_object* v_inheritedTraceOptions_3096_; uint8_t v_hasTrace_3097_; uint8_t v___x_3098_; 
v___x_3091_ = l_Lean_Meta_Tactic_BVDecide_Normalize_typeAnalysisPass;
v_toCold_3092_ = lean_ctor_get(v___y_3079_, 0);
v_options_3093_ = lean_ctor_get(v_toCold_3092_, 2);
v_name_3094_ = lean_ctor_get(v___x_3091_, 0);
v_run_x27_3095_ = lean_ctor_get(v___x_3091_, 1);
v_inheritedTraceOptions_3096_ = lean_ctor_get(v_toCold_3092_, 11);
v_hasTrace_3097_ = lean_ctor_get_uint8(v_options_3093_, sizeof(void*)*1);
v___x_3098_ = 1;
if (v_hasTrace_3097_ == 0)
{
lean_object* v___x_3099_; 
lean_inc_ref(v_run_x27_3095_);
lean_inc(v___y_3080_);
lean_inc_ref(v___y_3079_);
lean_inc(v___y_3083_);
lean_inc_ref(v___y_3087_);
lean_inc(v___y_3086_);
lean_inc_ref(v___y_3085_);
lean_inc(v___y_3090_);
lean_inc_ref(v___y_3089_);
lean_inc(v___y_3082_);
lean_inc(v___y_3081_);
lean_inc_ref(v___y_3088_);
v___x_3099_ = lean_apply_12(v_run_x27_3095_, v___y_3088_, v___y_3081_, v___y_3082_, v___y_3089_, v___y_3090_, v___y_3085_, v___y_3086_, v___y_3087_, v___y_3083_, v___y_3079_, v___y_3080_, lean_box(0));
v___y_2934_ = v___y_3079_;
v___y_2935_ = v___y_3080_;
v___y_2936_ = v___y_3081_;
v___y_2937_ = v___y_3082_;
v___y_2938_ = v___y_3083_;
v___y_2939_ = v___y_3084_;
v___y_2940_ = v___y_3085_;
v___y_2941_ = v___y_3086_;
v___y_2942_ = v___y_3087_;
v___y_2943_ = v___y_3088_;
v___y_2944_ = v___y_3089_;
v___y_2945_ = v___y_3090_;
v___y_2946_ = v___x_3098_;
v___y_2947_ = v___x_3099_;
goto v___jp_2933_;
}
else
{
lean_object* v___f_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; uint8_t v___x_3104_; 
lean_inc(v_name_3094_);
v___f_3100_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_3100_, 0, v_name_3094_);
v___x_3101_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_3102_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_3103_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_3104_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3096_, v_options_3093_, v___x_3103_);
if (v___x_3104_ == 0)
{
lean_object* v___x_3105_; uint8_t v___x_3106_; 
v___x_3105_ = l_Lean_trace_profiler;
v___x_3106_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_3093_, v___x_3105_);
if (v___x_3106_ == 0)
{
lean_object* v___x_3107_; 
lean_dec_ref(v___f_3100_);
lean_inc_ref(v_run_x27_3095_);
lean_inc(v___y_3080_);
lean_inc_ref(v___y_3079_);
lean_inc(v___y_3083_);
lean_inc_ref(v___y_3087_);
lean_inc(v___y_3086_);
lean_inc_ref(v___y_3085_);
lean_inc(v___y_3090_);
lean_inc_ref(v___y_3089_);
lean_inc(v___y_3082_);
lean_inc(v___y_3081_);
lean_inc_ref(v___y_3088_);
v___x_3107_ = lean_apply_12(v_run_x27_3095_, v___y_3088_, v___y_3081_, v___y_3082_, v___y_3089_, v___y_3090_, v___y_3085_, v___y_3086_, v___y_3087_, v___y_3083_, v___y_3079_, v___y_3080_, lean_box(0));
v___y_2934_ = v___y_3079_;
v___y_2935_ = v___y_3080_;
v___y_2936_ = v___y_3081_;
v___y_2937_ = v___y_3082_;
v___y_2938_ = v___y_3083_;
v___y_2939_ = v___y_3084_;
v___y_2940_ = v___y_3085_;
v___y_2941_ = v___y_3086_;
v___y_2942_ = v___y_3087_;
v___y_2943_ = v___y_3088_;
v___y_2944_ = v___y_3089_;
v___y_2945_ = v___y_3090_;
v___y_2946_ = v___x_3098_;
v___y_2947_ = v___x_3107_;
goto v___jp_2933_;
}
else
{
lean_inc_ref(v_run_x27_3095_);
v___y_3018_ = v___y_3079_;
v___y_3019_ = v___y_3080_;
v___y_3020_ = v___y_3081_;
v___y_3021_ = v___y_3082_;
v___y_3022_ = v_options_3093_;
v___y_3023_ = v_hasTrace_3097_;
v___y_3024_ = v___y_3083_;
v___y_3025_ = v___y_3084_;
v___y_3026_ = v___y_3085_;
v___y_3027_ = v___f_3100_;
v___y_3028_ = v___y_3087_;
v___y_3029_ = v___y_3086_;
v___y_3030_ = v___y_3088_;
v___y_3031_ = v___y_3089_;
v___y_3032_ = v___y_3090_;
v___y_3033_ = v___x_3102_;
v___y_3034_ = v___x_3104_;
v___y_3035_ = v___x_3101_;
v___y_3036_ = v_run_x27_3095_;
v___y_3037_ = v___x_3098_;
goto v___jp_3017_;
}
}
else
{
lean_inc_ref(v_run_x27_3095_);
v___y_3018_ = v___y_3079_;
v___y_3019_ = v___y_3080_;
v___y_3020_ = v___y_3081_;
v___y_3021_ = v___y_3082_;
v___y_3022_ = v_options_3093_;
v___y_3023_ = v_hasTrace_3097_;
v___y_3024_ = v___y_3083_;
v___y_3025_ = v___y_3084_;
v___y_3026_ = v___y_3085_;
v___y_3027_ = v___f_3100_;
v___y_3028_ = v___y_3087_;
v___y_3029_ = v___y_3086_;
v___y_3030_ = v___y_3088_;
v___y_3031_ = v___y_3089_;
v___y_3032_ = v___y_3090_;
v___y_3033_ = v___x_3102_;
v___y_3034_ = v___x_3104_;
v___y_3035_ = v___x_3101_;
v___y_3036_ = v_run_x27_3095_;
v___y_3037_ = v___x_3098_;
goto v___jp_3017_;
}
}
}
v___jp_3108_:
{
lean_object* v_config_3120_; uint8_t v_structures_3121_; 
v_config_3120_ = lean_ctor_get(v___y_3109_, 0);
v_structures_3121_ = lean_ctor_get_uint8(v_config_3120_, sizeof(void*)*3 + 5);
if (v_structures_3121_ == 0)
{
uint8_t v_enums_3122_; 
v_enums_3122_ = lean_ctor_get_uint8(v_config_3120_, sizeof(void*)*3 + 7);
if (v_enums_3122_ == 0)
{
v___y_2904_ = v_config_3120_;
v___y_2905_ = v___y_3109_;
v___y_2906_ = v___y_3110_;
v___y_2907_ = v___y_3111_;
v___y_2908_ = v___y_3112_;
v___y_2909_ = v___y_3113_;
v___y_2910_ = v___y_3114_;
v___y_2911_ = v___y_3115_;
v___y_2912_ = v___y_3116_;
v___y_2913_ = v___y_3117_;
v___y_2914_ = v___y_3118_;
v___y_2915_ = v___y_3119_;
goto v___jp_2903_;
}
else
{
v___y_3079_ = v___y_3118_;
v___y_3080_ = v___y_3119_;
v___y_3081_ = v___y_3110_;
v___y_3082_ = v___y_3111_;
v___y_3083_ = v___y_3117_;
v___y_3084_ = v_config_3120_;
v___y_3085_ = v___y_3114_;
v___y_3086_ = v___y_3115_;
v___y_3087_ = v___y_3116_;
v___y_3088_ = v___y_3109_;
v___y_3089_ = v___y_3112_;
v___y_3090_ = v___y_3113_;
goto v___jp_3078_;
}
}
else
{
v___y_3079_ = v___y_3118_;
v___y_3080_ = v___y_3119_;
v___y_3081_ = v___y_3110_;
v___y_3082_ = v___y_3111_;
v___y_3083_ = v___y_3117_;
v___y_3084_ = v_config_3120_;
v___y_3085_ = v___y_3114_;
v___y_3086_ = v___y_3115_;
v___y_3087_ = v___y_3116_;
v___y_3088_ = v___y_3109_;
v___y_3089_ = v___y_3112_;
v___y_3090_ = v___y_3113_;
goto v___jp_3078_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___boxed(lean_object* v_a_3134_, lean_object* v_a_3135_, lean_object* v_a_3136_, lean_object* v_a_3137_, lean_object* v_a_3138_, lean_object* v_a_3139_, lean_object* v_a_3140_, lean_object* v_a_3141_, lean_object* v_a_3142_, lean_object* v_a_3143_, lean_object* v_a_3144_, lean_object* v_a_3145_){
_start:
{
lean_object* v_res_3146_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline(v_a_3134_, v_a_3135_, v_a_3136_, v_a_3137_, v_a_3138_, v_a_3139_, v_a_3140_, v_a_3141_, v_a_3142_, v_a_3143_, v_a_3144_);
v_res_3146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3146_, 0, _res.v0);
}
lean_dec(v_a_3144_);
lean_dec_ref(v_a_3143_);
lean_dec(v_a_3142_);
lean_dec_ref(v_a_3141_);
lean_dec(v_a_3140_);
lean_dec_ref(v_a_3139_);
lean_dec(v_a_3138_);
lean_dec_ref(v_a_3137_);
lean_dec(v_a_3136_);
lean_dec(v_a_3135_);
lean_dec_ref(v_a_3134_);
return v_res_3146_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0(lean_object* v_____r_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_, lean_object* v___y_3154_, lean_object* v___y_3155_, lean_object* v___y_3156_, lean_object* v___y_3157_, lean_object* v___y_3158_){
_start:
{
lean_object* v___x_3160_; 
v___x_3160_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___boxed), 12, 0);
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg(v___x_3160_, v___y_3148_, v___y_3149_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_, v___y_3155_, v___y_3156_, v___y_3157_, v___y_3158_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0___boxed(lean_object* v_____r_3163_, lean_object* v___y_3164_, lean_object* v___y_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_, lean_object* v___y_3168_, lean_object* v___y_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_, lean_object* v___y_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_){
_start:
{
lean_object* v_res_3176_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0(v_____r_3163_, v___y_3164_, v___y_3165_, v___y_3166_, v___y_3167_, v___y_3168_, v___y_3169_, v___y_3170_, v___y_3171_, v___y_3172_, v___y_3173_, v___y_3174_);
v_res_3176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3176_, 0, _res.v0);
}
lean_dec(v___y_3174_);
lean_dec_ref(v___y_3173_);
lean_dec(v___y_3172_);
lean_dec_ref(v___y_3171_);
lean_dec(v___y_3170_);
lean_dec_ref(v___y_3169_);
lean_dec(v___y_3168_);
lean_dec_ref(v___y_3167_);
lean_dec(v___y_3166_);
lean_dec(v___y_3165_);
lean_dec_ref(v___y_3164_);
return v_res_3176_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(lean_object* v_hyps_x3f_3177_, lean_object* v___f_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_, lean_object* v___y_3183_, lean_object* v___y_3184_, lean_object* v___y_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_){
_start:
{
if (lean_obj_tag(v_hyps_x3f_3177_) == 1)
{
lean_object* v_val_3191_; lean_object* v___x_3192_; lean_object* v_caches_3193_; lean_object* v_typeAnalysis_3194_; lean_object* v_target_3195_; uint8_t v_didChange_3196_; lean_object* v_eprBvProblem_3197_; lean_object* v___x_3199_; uint8_t v_isShared_3200_; uint8_t v_isSharedCheck_3207_; 
v_val_3191_ = lean_ctor_get(v_hyps_x3f_3177_, 0);
v___x_3192_ = lean_st_ref_take(v___y_3180_);
v_caches_3193_ = lean_ctor_get(v___x_3192_, 0);
v_typeAnalysis_3194_ = lean_ctor_get(v___x_3192_, 1);
v_target_3195_ = lean_ctor_get(v___x_3192_, 2);
v_didChange_3196_ = lean_ctor_get_uint8(v___x_3192_, sizeof(void*)*5);
v_eprBvProblem_3197_ = lean_ctor_get(v___x_3192_, 4);
v_isSharedCheck_3207_ = !lean_is_exclusive(v___x_3192_);
if (v_isSharedCheck_3207_ == 0)
{
lean_object* v_unused_3208_; 
v_unused_3208_ = lean_ctor_get(v___x_3192_, 3);
lean_dec(v_unused_3208_);
v___x_3199_ = v___x_3192_;
v_isShared_3200_ = v_isSharedCheck_3207_;
goto v_resetjp_3198_;
}
else
{
lean_inc(v_eprBvProblem_3197_);
lean_inc(v_target_3195_);
lean_inc(v_typeAnalysis_3194_);
lean_inc(v_caches_3193_);
lean_dec(v___x_3192_);
v___x_3199_ = lean_box(0);
v_isShared_3200_ = v_isSharedCheck_3207_;
goto v_resetjp_3198_;
}
v_resetjp_3198_:
{
lean_object* v___x_3201_; lean_object* v___x_3203_; 
v___x_3201_ = lean_box(0);
lean_inc(v_val_3191_);
if (v_isShared_3200_ == 0)
{
lean_ctor_set(v___x_3199_, 3, v_val_3191_);
v___x_3203_ = v___x_3199_;
goto v_reusejp_3202_;
}
else
{
lean_object* v_reuseFailAlloc_3206_; 
v_reuseFailAlloc_3206_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3206_, 0, v_caches_3193_);
lean_ctor_set(v_reuseFailAlloc_3206_, 1, v_typeAnalysis_3194_);
lean_ctor_set(v_reuseFailAlloc_3206_, 2, v_target_3195_);
lean_ctor_set(v_reuseFailAlloc_3206_, 3, v_val_3191_);
lean_ctor_set(v_reuseFailAlloc_3206_, 4, v_eprBvProblem_3197_);
lean_ctor_set_uint8(v_reuseFailAlloc_3206_, sizeof(void*)*5, v_didChange_3196_);
v___x_3203_ = v_reuseFailAlloc_3206_;
goto v_reusejp_3202_;
}
v_reusejp_3202_:
{
lean_object* v___x_3204_; lean_object* v___x_3205_; 
v___x_3204_ = lean_st_ref_put(v___y_3180_, v___x_3203_);
lean_inc(v___y_3189_);
lean_inc_ref(v___y_3188_);
lean_inc(v___y_3187_);
lean_inc_ref(v___y_3186_);
lean_inc(v___y_3185_);
lean_inc_ref(v___y_3184_);
lean_inc(v___y_3183_);
lean_inc_ref(v___y_3182_);
lean_inc(v___y_3181_);
lean_inc(v___y_3180_);
lean_inc_ref(v___y_3179_);
v___x_3205_ = lean_apply_13(v___f_3178_, v___x_3201_, v___y_3179_, v___y_3180_, v___y_3181_, v___y_3182_, v___y_3183_, v___y_3184_, v___y_3185_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3205_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3205_);
lean_dec_ref(v___x_3205_);
return _res;
}
}
}
else
{
lean_object* v___y_3209_; uint8_t v___y_3210_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps(v___y_3179_, v___y_3180_, v___y_3181_, v___y_3182_, v___y_3183_, v___y_3184_, v___y_3185_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_);
v___y_3209_ = _res.v0;
v___y_3210_ = _res.v1;
}
if (v___y_3210_ == 0)
{
uint8_t v___x_3211_; 
v___x_3211_ = lean_unbox(v___y_3209_);
if (v___x_3211_ == 0)
{
lean_object* v___x_3212_; lean_object* v___x_3213_; 
lean_dec(v___y_3209_);
v___x_3212_ = lean_box(0);
lean_inc(v___y_3189_);
lean_inc_ref(v___y_3188_);
lean_inc(v___y_3187_);
lean_inc_ref(v___y_3186_);
lean_inc(v___y_3185_);
lean_inc_ref(v___y_3184_);
lean_inc(v___y_3183_);
lean_inc_ref(v___y_3182_);
lean_inc(v___y_3181_);
lean_inc(v___y_3180_);
lean_inc_ref(v___y_3179_);
v___x_3213_ = lean_apply_13(v___f_3178_, v___x_3212_, v___y_3179_, v___y_3180_, v___y_3181_, v___y_3182_, v___y_3183_, v___y_3184_, v___y_3185_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3213_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3213_);
lean_dec_ref(v___x_3213_);
return _res;
}
else
{
lean_dec_ref(v___f_3178_);
struct lean_results_1 _res = {v___y_3209_, v___y_3210_};
return _res;
}
}
else
{
lean_dec_ref(v___f_3178_);
struct lean_results_1 _res = {v___y_3209_, v___y_3210_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1___boxed(lean_object* v_hyps_x3f_3214_, lean_object* v___f_3215_, lean_object* v___y_3216_, lean_object* v___y_3217_, lean_object* v___y_3218_, lean_object* v___y_3219_, lean_object* v___y_3220_, lean_object* v___y_3221_, lean_object* v___y_3222_, lean_object* v___y_3223_, lean_object* v___y_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_, lean_object* v___y_3227_){
_start:
{
lean_object* v_res_3228_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3214_, v___f_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_);
v_res_3228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3228_, 0, _res.v0);
}
lean_dec(v___y_3226_);
lean_dec_ref(v___y_3225_);
lean_dec(v___y_3224_);
lean_dec_ref(v___y_3223_);
lean_dec(v___y_3222_);
lean_dec_ref(v___y_3221_);
lean_dec(v___y_3220_);
lean_dec_ref(v___y_3219_);
lean_dec(v___y_3218_);
lean_dec(v___y_3217_);
lean_dec_ref(v___y_3216_);
lean_dec(v_hyps_x3f_3214_);
return v_res_3228_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2(lean_object* v_x_3234_, lean_object* v___y_3235_, lean_object* v___y_3236_, lean_object* v___y_3237_, lean_object* v___y_3238_, lean_object* v___y_3239_, lean_object* v___y_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_){
_start:
{
lean_object* v___x_3247_; uint8_t v_tag_3248_; 
v___x_3247_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2));
v_tag_3248_ = 0;
struct lean_results_1 _res = {v___x_3247_, v_tag_3248_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___boxed(lean_object* v_x_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_){
_start:
{
lean_object* v_res_3262_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2(v_x_3249_, v___y_3250_, v___y_3251_, v___y_3252_, v___y_3253_, v___y_3254_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_);
v_res_3262_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3262_, 0, _res.v0);
}
lean_dec(v___y_3260_);
lean_dec_ref(v___y_3259_);
lean_dec(v___y_3258_);
lean_dec_ref(v___y_3257_);
lean_dec(v___y_3256_);
lean_dec_ref(v___y_3255_);
lean_dec(v___y_3254_);
lean_dec_ref(v___y_3253_);
lean_dec(v___y_3252_);
lean_dec(v___y_3251_);
lean_dec_ref(v___y_3250_);
lean_dec_ref(v_x_3249_);
return v_res_3262_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(lean_object* v_hyps_x3f_3265_, lean_object* v_a_3266_, lean_object* v_a_3267_, lean_object* v_a_3268_, lean_object* v_a_3269_, lean_object* v_a_3270_, lean_object* v_a_3271_, lean_object* v_a_3272_, lean_object* v_a_3273_, lean_object* v_a_3274_, lean_object* v_a_3275_, lean_object* v_a_3276_){
_start:
{
lean_object* v_toCold_3278_; lean_object* v_options_3279_; lean_object* v_inheritedTraceOptions_3280_; uint8_t v_hasTrace_3281_; lean_object* v___f_3282_; 
v_toCold_3278_ = lean_ctor_get(v_a_3275_, 0);
v_options_3279_ = lean_ctor_get(v_toCold_3278_, 2);
v_inheritedTraceOptions_3280_ = lean_ctor_get(v_toCold_3278_, 11);
v_hasTrace_3281_ = lean_ctor_get_uint8(v_options_3279_, sizeof(void*)*1);
v___f_3282_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__0));
if (v_hasTrace_3281_ == 0)
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3265_, v___f_3282_, v_a_3266_, v_a_3267_, v_a_3268_, v_a_3269_, v_a_3270_, v_a_3271_, v_a_3272_, v_a_3273_, v_a_3274_, v_a_3275_, v_a_3276_);
}
else
{
lean_object* v___f_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___x_3288_; uint8_t v___x_3289_; lean_object* v___y_3291_; lean_object* v___y_3292_; lean_object* v_a_3293_; lean_object* v___y_3307_; lean_object* v___y_3308_; lean_object* v_a_3309_; 
v___f_3285_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__1));
v___x_3286_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_3287_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_3288_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_3289_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3280_, v_options_3279_, v___x_3288_);
if (v___x_3289_ == 0)
{
lean_object* v___x_3334_; uint8_t v___x_3335_; 
v___x_3334_ = l_Lean_trace_profiler;
v___x_3335_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_3279_, v___x_3334_);
if (v___x_3335_ == 0)
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3265_, v___f_3282_, v_a_3266_, v_a_3267_, v_a_3268_, v_a_3269_, v_a_3270_, v_a_3271_, v_a_3272_, v_a_3273_, v_a_3274_, v_a_3275_, v_a_3276_);
}
else
{
goto v___jp_3319_;
}
}
else
{
goto v___jp_3319_;
}
v___jp_3290_:
{
lean_object* v___x_3294_; double v___x_3295_; double v___x_3296_; double v___x_3297_; double v___x_3298_; double v___x_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; 
v___x_3294_ = lean_io_mono_nanos_now();
v___x_3295_ = lean_float_of_nat(v___y_3292_);
lean_dec(v___y_3292_);
v___x_3296_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3297_ = lean_float_div(v___x_3295_, v___x_3296_);
v___x_3298_ = lean_float_of_nat(v___x_3294_);
lean_dec(v___x_3294_);
v___x_3299_ = lean_float_div(v___x_3298_, v___x_3296_);
v___x_3300_ = lean_box_float(v___x_3297_);
v___x_3301_ = lean_box_float(v___x_3299_);
v___x_3302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3302_, 0, v___x_3300_);
lean_ctor_set(v___x_3302_, 1, v___x_3301_);
v___x_3303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3303_, 0, v_a_3293_);
lean_ctor_set(v___x_3303_, 1, v___x_3302_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___x_3286_, v_hasTrace_3281_, v___x_3287_, v_options_3279_, v___x_3289_, v___y_3291_, v___f_3285_, v___x_3303_, v_a_3266_, v_a_3267_, v_a_3268_, v_a_3269_, v_a_3270_, v_a_3271_, v_a_3272_, v_a_3273_, v_a_3274_, v_a_3275_, v_a_3276_);
}
v___jp_3306_:
{
lean_object* v___x_3310_; double v___x_3311_; double v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; 
v___x_3310_ = lean_io_get_num_heartbeats();
v___x_3311_ = lean_float_of_nat(v___y_3308_);
lean_dec(v___y_3308_);
v___x_3312_ = lean_float_of_nat(v___x_3310_);
lean_dec(v___x_3310_);
v___x_3313_ = lean_box_float(v___x_3311_);
v___x_3314_ = lean_box_float(v___x_3312_);
v___x_3315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3315_, 0, v___x_3313_);
lean_ctor_set(v___x_3315_, 1, v___x_3314_);
v___x_3316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3316_, 0, v_a_3309_);
lean_ctor_set(v___x_3316_, 1, v___x_3315_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___x_3286_, v_hasTrace_3281_, v___x_3287_, v_options_3279_, v___x_3289_, v___y_3307_, v___f_3285_, v___x_3316_, v_a_3266_, v_a_3267_, v_a_3268_, v_a_3269_, v_a_3270_, v_a_3271_, v_a_3272_, v_a_3273_, v_a_3274_, v_a_3275_, v_a_3276_);
}
v___jp_3319_:
{
lean_object* v___y_3320_; uint8_t v___y_3321_; lean_object* v___x_3322_; uint8_t v___x_3323_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v_a_3276_);
v___y_3320_ = _res.v0;
v___y_3321_ = _res.v1;
}
v___x_3322_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3323_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_3279_, v___x_3322_);
if (v___x_3323_ == 0)
{
lean_object* v___x_3324_; lean_object* v___y_3325_; uint8_t v___y_3326_; 
v___x_3324_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3265_, v___f_3282_, v_a_3266_, v_a_3267_, v_a_3268_, v_a_3269_, v_a_3270_, v_a_3271_, v_a_3272_, v_a_3273_, v_a_3274_, v_a_3275_, v_a_3276_);
v___y_3325_ = _res.v0;
v___y_3326_ = _res.v1;
}
if (v___y_3326_ == 0)
{
lean_object* v___x_3327_; 
v___x_3327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3327_, 0, v___y_3325_);
v___y_3291_ = v___y_3320_;
v___y_3292_ = v___x_3324_;
v_a_3293_ = v___x_3327_;
goto v___jp_3290_;
}
else
{
lean_object* v___x_3328_; 
v___x_3328_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3328_, 0, v___y_3325_);
v___y_3291_ = v___y_3320_;
v___y_3292_ = v___x_3324_;
v_a_3293_ = v___x_3328_;
goto v___jp_3290_;
}
}
else
{
lean_object* v___x_3329_; lean_object* v___y_3330_; uint8_t v___y_3331_; 
v___x_3329_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3265_, v___f_3282_, v_a_3266_, v_a_3267_, v_a_3268_, v_a_3269_, v_a_3270_, v_a_3271_, v_a_3272_, v_a_3273_, v_a_3274_, v_a_3275_, v_a_3276_);
v___y_3330_ = _res.v0;
v___y_3331_ = _res.v1;
}
if (v___y_3331_ == 0)
{
lean_object* v___x_3332_; 
v___x_3332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3332_, 0, v___y_3330_);
v___y_3307_ = v___y_3320_;
v___y_3308_ = v___x_3329_;
v_a_3309_ = v___x_3332_;
goto v___jp_3306_;
}
else
{
lean_object* v___x_3333_; 
v___x_3333_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3333_, 0, v___y_3330_);
v___y_3307_ = v___y_3320_;
v___y_3308_ = v___x_3329_;
v_a_3309_ = v___x_3333_;
goto v___jp_3306_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___boxed(lean_object* v_hyps_x3f_3338_, lean_object* v_a_3339_, lean_object* v_a_3340_, lean_object* v_a_3341_, lean_object* v_a_3342_, lean_object* v_a_3343_, lean_object* v_a_3344_, lean_object* v_a_3345_, lean_object* v_a_3346_, lean_object* v_a_3347_, lean_object* v_a_3348_, lean_object* v_a_3349_, lean_object* v_a_3350_){
_start:
{
lean_object* v_res_3351_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(v_hyps_x3f_3338_, v_a_3339_, v_a_3340_, v_a_3341_, v_a_3342_, v_a_3343_, v_a_3344_, v_a_3345_, v_a_3346_, v_a_3347_, v_a_3348_, v_a_3349_);
v_res_3351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3351_, 0, _res.v0);
}
lean_dec(v_a_3349_);
lean_dec_ref(v_a_3348_);
lean_dec(v_a_3347_);
lean_dec_ref(v_a_3346_);
lean_dec(v_a_3345_);
lean_dec_ref(v_a_3344_);
lean_dec(v_a_3343_);
lean_dec_ref(v_a_3342_);
lean_dec(v_a_3341_);
lean_dec(v_a_3340_);
lean_dec_ref(v_a_3339_);
lean_dec(v_hyps_x3f_3338_);
return v_res_3351_;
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
