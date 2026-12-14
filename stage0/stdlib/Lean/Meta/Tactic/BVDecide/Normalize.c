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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___f_502_; lean_object* v___x_17956__overap_503_; lean_object* v___x_504_; 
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
v___x_17956__overap_503_ = lean_panic_fn_borrowed(v___f_502_, v_msg_432_);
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
v___x_504_ = lean_apply_12(v___x_17956__overap_503_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_, v___y_438_, v___y_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_, lean_box(0));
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0(lean_object* v___x_783_, lean_object* v_rewrite_784_, lean_object* v_name_785_, lean_object* v_source_786_, lean_object* v_boundSorts_787_, lean_object* v_introductionTemplates_788_, lean_object* v_value_789_, lean_object* v_xs_790_, lean_object* v_body_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_){
_start:
{
lean_object* v___x_804_; uint8_t v___x_805_; 
v___x_804_ = lean_array_get_size(v_xs_790_);
v___x_805_ = lean_nat_dec_eq(v___x_804_, v___x_783_);
if (v___x_805_ == 0)
{
lean_object* v___x_806_; lean_object* v___x_807_; 
lean_dec_ref(v_body_791_);
lean_dec_ref(v_xs_790_);
lean_dec_ref(v_value_789_);
lean_dec_ref(v_introductionTemplates_788_);
lean_dec_ref(v_boundSorts_787_);
lean_dec(v_source_786_);
lean_dec(v_name_785_);
lean_dec_ref(v_rewrite_784_);
v___x_806_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__3, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__3);
v___x_807_ = l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0(v___x_806_, v___y_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_, v___y_802_);
return v___x_807_;
}
else
{
lean_object* v___x_808_; 
v___x_808_ = l_Lean_Meta_Sym_shareCommon(v_body_791_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_, v___y_802_);
if (lean_obj_tag(v___x_808_) == 0)
{
lean_object* v_a_809_; lean_object* v___x_810_; 
v_a_809_ = lean_ctor_get(v___x_808_, 0);
lean_inc(v_a_809_);
lean_dec_ref_known(v___x_808_, 1);
lean_inc(v___y_802_);
lean_inc_ref(v___y_801_);
lean_inc(v___y_800_);
lean_inc_ref(v___y_799_);
lean_inc(v___y_798_);
lean_inc_ref(v___y_797_);
lean_inc(v___y_796_);
lean_inc_ref(v___y_795_);
lean_inc(v___y_794_);
lean_inc(v___y_793_);
lean_inc_ref(v___y_792_);
v___x_810_ = lean_apply_13(v_rewrite_784_, v_a_809_, v___y_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_, v___y_802_, lean_box(0));
if (lean_obj_tag(v___x_810_) == 0)
{
lean_object* v_a_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_883_; 
v_a_811_ = lean_ctor_get(v___x_810_, 0);
v_isSharedCheck_883_ = !lean_is_exclusive(v___x_810_);
if (v_isSharedCheck_883_ == 0)
{
v___x_813_ = v___x_810_;
v_isShared_814_ = v_isSharedCheck_883_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_a_811_);
lean_dec(v___x_810_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_883_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v_type_815_; lean_object* v_type_x27_816_; lean_object* v_proof_x3f_817_; uint8_t v___x_818_; 
v_type_815_ = lean_ctor_get(v_a_811_, 0);
lean_inc_ref(v_type_815_);
v_type_x27_816_ = lean_ctor_get(v_a_811_, 1);
lean_inc_ref(v_type_x27_816_);
v_proof_x3f_817_ = lean_ctor_get(v_a_811_, 2);
lean_inc(v_proof_x3f_817_);
lean_dec(v_a_811_);
v___x_818_ = l_Lean_Expr_isTrue(v_type_x27_816_);
if (v___x_818_ == 0)
{
lean_object* v___x_819_; 
lean_del_object(v___x_813_);
lean_inc_ref(v_type_x27_816_);
lean_inc_ref(v_xs_790_);
v___x_819_ = l_Lean_Meta_Sym_mkForallFVarsS(v_xs_790_, v_type_x27_816_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, v___y_801_, v___y_802_);
if (lean_obj_tag(v___x_819_) == 0)
{
lean_object* v_a_820_; lean_object* v___x_822_; uint8_t v_isShared_823_; uint8_t v_isSharedCheck_870_; 
v_a_820_ = lean_ctor_get(v___x_819_, 0);
v_isSharedCheck_870_ = !lean_is_exclusive(v___x_819_);
if (v_isSharedCheck_870_ == 0)
{
v___x_822_ = v___x_819_;
v_isShared_823_ = v_isSharedCheck_870_;
goto v_resetjp_821_;
}
else
{
lean_inc(v_a_820_);
lean_dec(v___x_819_);
v___x_822_ = lean_box(0);
v_isShared_823_ = v_isSharedCheck_870_;
goto v_resetjp_821_;
}
v_resetjp_821_:
{
lean_object* v___y_825_; lean_object* v___y_834_; lean_object* v___x_866_; 
v___x_866_ = l_Lean_mkAppN(v_value_789_, v_xs_790_);
if (lean_obj_tag(v_proof_x3f_817_) == 0)
{
lean_dec_ref(v_type_x27_816_);
lean_dec_ref(v_type_815_);
v___y_834_ = v___x_866_;
goto v___jp_833_;
}
else
{
lean_object* v_val_867_; lean_object* v___x_868_; lean_object* v___x_869_; 
v_val_867_ = lean_ctor_get(v_proof_x3f_817_, 0);
lean_inc(v_val_867_);
lean_dec_ref_known(v_proof_x3f_817_, 1);
v___x_868_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__19, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__19_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__19);
v___x_869_ = l_Lean_mkApp4(v___x_868_, v_type_815_, v_type_x27_816_, v_val_867_, v___x_866_);
v___y_834_ = v___x_869_;
goto v___jp_833_;
}
v___jp_824_:
{
lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_831_; 
v___x_826_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_826_, 0, v_name_785_);
lean_ctor_set(v___x_826_, 1, v_a_820_);
lean_ctor_set(v___x_826_, 2, v___y_825_);
lean_ctor_set(v___x_826_, 3, v_source_786_);
v___x_827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_827_, 0, v___x_826_);
lean_ctor_set(v___x_827_, 1, v_boundSorts_787_);
v___x_828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_828_, 0, v___x_827_);
lean_ctor_set(v___x_828_, 1, v_introductionTemplates_788_);
v___x_829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_829_, 0, v___x_828_);
if (v_isShared_823_ == 0)
{
lean_ctor_set(v___x_822_, 0, v___x_829_);
v___x_831_ = v___x_822_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_832_; 
v_reuseFailAlloc_832_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_832_, 0, v___x_829_);
v___x_831_ = v_reuseFailAlloc_832_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
return v___x_831_;
}
}
v___jp_833_:
{
uint8_t v___x_835_; lean_object* v___x_836_; 
v___x_835_ = 1;
v___x_836_ = l_Lean_Meta_mkLambdaFVars(v_xs_790_, v___y_834_, v___x_818_, v___x_805_, v___x_818_, v___x_805_, v___x_835_, v___y_799_, v___y_800_, v___y_801_, v___y_802_);
lean_dec_ref(v_xs_790_);
if (lean_obj_tag(v___x_836_) == 0)
{
lean_object* v_toCold_837_; lean_object* v_options_838_; uint8_t v_hasTrace_839_; 
v_toCold_837_ = lean_ctor_get(v___y_801_, 0);
v_options_838_ = lean_ctor_get(v_toCold_837_, 2);
v_hasTrace_839_ = lean_ctor_get_uint8(v_options_838_, sizeof(void*)*1);
if (v_hasTrace_839_ == 0)
{
lean_object* v_a_840_; 
v_a_840_ = lean_ctor_get(v___x_836_, 0);
lean_inc(v_a_840_);
lean_dec_ref_known(v___x_836_, 1);
v___y_825_ = v_a_840_;
goto v___jp_824_;
}
else
{
lean_object* v_a_841_; lean_object* v_inheritedTraceOptions_842_; lean_object* v___x_843_; lean_object* v___x_844_; uint8_t v___x_845_; 
v_a_841_ = lean_ctor_get(v___x_836_, 0);
lean_inc(v_a_841_);
lean_dec_ref_known(v___x_836_, 1);
v_inheritedTraceOptions_842_ = lean_ctor_get(v_toCold_837_, 11);
v___x_843_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8));
v___x_844_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11);
v___x_845_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_842_, v_options_838_, v___x_844_);
if (v___x_845_ == 0)
{
v___y_825_ = v_a_841_;
goto v___jp_824_;
}
else
{
lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; 
v___x_846_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__13, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__13_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__13);
lean_inc(v_a_820_);
v___x_847_ = l_Lean_MessageData_ofExpr(v_a_820_);
v___x_848_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_848_, 0, v___x_846_);
lean_ctor_set(v___x_848_, 1, v___x_847_);
v___x_849_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(v___x_843_, v___x_848_, v___y_799_, v___y_800_, v___y_801_, v___y_802_);
if (lean_obj_tag(v___x_849_) == 0)
{
lean_dec_ref_known(v___x_849_, 1);
v___y_825_ = v_a_841_;
goto v___jp_824_;
}
else
{
lean_object* v_a_850_; lean_object* v___x_852_; uint8_t v_isShared_853_; uint8_t v_isSharedCheck_857_; 
lean_dec(v_a_841_);
lean_del_object(v___x_822_);
lean_dec(v_a_820_);
lean_dec_ref(v_introductionTemplates_788_);
lean_dec_ref(v_boundSorts_787_);
lean_dec(v_source_786_);
lean_dec(v_name_785_);
v_a_850_ = lean_ctor_get(v___x_849_, 0);
v_isSharedCheck_857_ = !lean_is_exclusive(v___x_849_);
if (v_isSharedCheck_857_ == 0)
{
v___x_852_ = v___x_849_;
v_isShared_853_ = v_isSharedCheck_857_;
goto v_resetjp_851_;
}
else
{
lean_inc(v_a_850_);
lean_dec(v___x_849_);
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
}
}
else
{
lean_object* v_a_858_; lean_object* v___x_860_; uint8_t v_isShared_861_; uint8_t v_isSharedCheck_865_; 
lean_del_object(v___x_822_);
lean_dec(v_a_820_);
lean_dec_ref(v_introductionTemplates_788_);
lean_dec_ref(v_boundSorts_787_);
lean_dec(v_source_786_);
lean_dec(v_name_785_);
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
}
}
else
{
lean_object* v_a_871_; lean_object* v___x_873_; uint8_t v_isShared_874_; uint8_t v_isSharedCheck_878_; 
lean_dec(v_proof_x3f_817_);
lean_dec_ref(v_type_x27_816_);
lean_dec_ref(v_type_815_);
lean_dec_ref(v_xs_790_);
lean_dec_ref(v_value_789_);
lean_dec_ref(v_introductionTemplates_788_);
lean_dec_ref(v_boundSorts_787_);
lean_dec(v_source_786_);
lean_dec(v_name_785_);
v_a_871_ = lean_ctor_get(v___x_819_, 0);
v_isSharedCheck_878_ = !lean_is_exclusive(v___x_819_);
if (v_isSharedCheck_878_ == 0)
{
v___x_873_ = v___x_819_;
v_isShared_874_ = v_isSharedCheck_878_;
goto v_resetjp_872_;
}
else
{
lean_inc(v_a_871_);
lean_dec(v___x_819_);
v___x_873_ = lean_box(0);
v_isShared_874_ = v_isSharedCheck_878_;
goto v_resetjp_872_;
}
v_resetjp_872_:
{
lean_object* v___x_876_; 
if (v_isShared_874_ == 0)
{
v___x_876_ = v___x_873_;
goto v_reusejp_875_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v_a_871_);
v___x_876_ = v_reuseFailAlloc_877_;
goto v_reusejp_875_;
}
v_reusejp_875_:
{
return v___x_876_;
}
}
}
}
else
{
lean_object* v___x_879_; lean_object* v___x_881_; 
lean_dec(v_proof_x3f_817_);
lean_dec_ref(v_type_x27_816_);
lean_dec_ref(v_type_815_);
lean_dec_ref(v_xs_790_);
lean_dec_ref(v_value_789_);
lean_dec_ref(v_introductionTemplates_788_);
lean_dec_ref(v_boundSorts_787_);
lean_dec(v_source_786_);
lean_dec(v_name_785_);
v___x_879_ = lean_box(0);
if (v_isShared_814_ == 0)
{
lean_ctor_set(v___x_813_, 0, v___x_879_);
v___x_881_ = v___x_813_;
goto v_reusejp_880_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v___x_879_);
v___x_881_ = v_reuseFailAlloc_882_;
goto v_reusejp_880_;
}
v_reusejp_880_:
{
return v___x_881_;
}
}
}
}
else
{
lean_object* v_a_884_; lean_object* v___x_886_; uint8_t v_isShared_887_; uint8_t v_isSharedCheck_891_; 
lean_dec_ref(v_xs_790_);
lean_dec_ref(v_value_789_);
lean_dec_ref(v_introductionTemplates_788_);
lean_dec_ref(v_boundSorts_787_);
lean_dec(v_source_786_);
lean_dec(v_name_785_);
v_a_884_ = lean_ctor_get(v___x_810_, 0);
v_isSharedCheck_891_ = !lean_is_exclusive(v___x_810_);
if (v_isSharedCheck_891_ == 0)
{
v___x_886_ = v___x_810_;
v_isShared_887_ = v_isSharedCheck_891_;
goto v_resetjp_885_;
}
else
{
lean_inc(v_a_884_);
lean_dec(v___x_810_);
v___x_886_ = lean_box(0);
v_isShared_887_ = v_isSharedCheck_891_;
goto v_resetjp_885_;
}
v_resetjp_885_:
{
lean_object* v___x_889_; 
if (v_isShared_887_ == 0)
{
v___x_889_ = v___x_886_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_890_; 
v_reuseFailAlloc_890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_890_, 0, v_a_884_);
v___x_889_ = v_reuseFailAlloc_890_;
goto v_reusejp_888_;
}
v_reusejp_888_:
{
return v___x_889_;
}
}
}
}
else
{
lean_object* v_a_892_; lean_object* v___x_894_; uint8_t v_isShared_895_; uint8_t v_isSharedCheck_899_; 
lean_dec_ref(v_xs_790_);
lean_dec_ref(v_value_789_);
lean_dec_ref(v_introductionTemplates_788_);
lean_dec_ref(v_boundSorts_787_);
lean_dec(v_source_786_);
lean_dec(v_name_785_);
lean_dec_ref(v_rewrite_784_);
v_a_892_ = lean_ctor_get(v___x_808_, 0);
v_isSharedCheck_899_ = !lean_is_exclusive(v___x_808_);
if (v_isSharedCheck_899_ == 0)
{
v___x_894_ = v___x_808_;
v_isShared_895_ = v_isSharedCheck_899_;
goto v_resetjp_893_;
}
else
{
lean_inc(v_a_892_);
lean_dec(v___x_808_);
v___x_894_ = lean_box(0);
v_isShared_895_ = v_isSharedCheck_899_;
goto v_resetjp_893_;
}
v_resetjp_893_:
{
lean_object* v___x_897_; 
if (v_isShared_895_ == 0)
{
v___x_897_ = v___x_894_;
goto v_reusejp_896_;
}
else
{
lean_object* v_reuseFailAlloc_898_; 
v_reuseFailAlloc_898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_898_, 0, v_a_892_);
v___x_897_ = v_reuseFailAlloc_898_;
goto v_reusejp_896_;
}
v_reusejp_896_:
{
return v___x_897_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___boxed(lean_object** _args){
lean_object* v___x_900_ = _args[0];
lean_object* v_rewrite_901_ = _args[1];
lean_object* v_name_902_ = _args[2];
lean_object* v_source_903_ = _args[3];
lean_object* v_boundSorts_904_ = _args[4];
lean_object* v_introductionTemplates_905_ = _args[5];
lean_object* v_value_906_ = _args[6];
lean_object* v_xs_907_ = _args[7];
lean_object* v_body_908_ = _args[8];
lean_object* v___y_909_ = _args[9];
lean_object* v___y_910_ = _args[10];
lean_object* v___y_911_ = _args[11];
lean_object* v___y_912_ = _args[12];
lean_object* v___y_913_ = _args[13];
lean_object* v___y_914_ = _args[14];
lean_object* v___y_915_ = _args[15];
lean_object* v___y_916_ = _args[16];
lean_object* v___y_917_ = _args[17];
lean_object* v___y_918_ = _args[18];
lean_object* v___y_919_ = _args[19];
lean_object* v___y_920_ = _args[20];
_start:
{
lean_object* v_res_921_; 
v_res_921_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0(v___x_900_, v_rewrite_901_, v_name_902_, v_source_903_, v_boundSorts_904_, v_introductionTemplates_905_, v_value_906_, v_xs_907_, v_body_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_, v___y_915_, v___y_916_, v___y_917_, v___y_918_, v___y_919_);
lean_dec(v___y_919_);
lean_dec_ref(v___y_918_);
lean_dec(v___y_917_);
lean_dec_ref(v___y_916_);
lean_dec(v___y_915_);
lean_dec_ref(v___y_914_);
lean_dec(v___y_913_);
lean_dec_ref(v___y_912_);
lean_dec(v___y_911_);
lean_dec(v___y_910_);
lean_dec_ref(v___y_909_);
lean_dec(v___x_900_);
return v_res_921_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact(lean_object* v_rewrite_922_, lean_object* v_fact_923_, lean_object* v_a_924_, lean_object* v_a_925_, lean_object* v_a_926_, lean_object* v_a_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_){
_start:
{
lean_object* v_toQuantifiedFact_936_; lean_object* v_hyp_937_; lean_object* v_introductionTemplates_938_; lean_object* v_boundSorts_939_; lean_object* v_name_940_; lean_object* v_type_941_; lean_object* v_value_942_; lean_object* v_source_943_; lean_object* v_n_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___f_947_; lean_object* v___x_948_; uint8_t v___x_949_; lean_object* v___x_950_; 
v_toQuantifiedFact_936_ = lean_ctor_get(v_fact_923_, 0);
lean_inc_ref(v_toQuantifiedFact_936_);
v_hyp_937_ = lean_ctor_get(v_toQuantifiedFact_936_, 0);
lean_inc_ref(v_hyp_937_);
v_introductionTemplates_938_ = lean_ctor_get(v_fact_923_, 1);
lean_inc_ref(v_introductionTemplates_938_);
lean_dec_ref(v_fact_923_);
v_boundSorts_939_ = lean_ctor_get(v_toQuantifiedFact_936_, 1);
lean_inc_ref(v_boundSorts_939_);
lean_dec_ref(v_toQuantifiedFact_936_);
v_name_940_ = lean_ctor_get(v_hyp_937_, 0);
lean_inc(v_name_940_);
v_type_941_ = lean_ctor_get(v_hyp_937_, 1);
lean_inc_ref(v_type_941_);
v_value_942_ = lean_ctor_get(v_hyp_937_, 2);
lean_inc_ref(v_value_942_);
v_source_943_ = lean_ctor_get(v_hyp_937_, 3);
lean_inc(v_source_943_);
lean_dec_ref(v_hyp_937_);
v_n_944_ = lean_array_get_size(v_boundSorts_939_);
v___x_945_ = lean_unsigned_to_nat(2u);
v___x_946_ = lean_nat_mul(v___x_945_, v_n_944_);
lean_inc(v___x_946_);
v___f_947_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___boxed), 21, 7);
lean_closure_set(v___f_947_, 0, v___x_946_);
lean_closure_set(v___f_947_, 1, v_rewrite_922_);
lean_closure_set(v___f_947_, 2, v_name_940_);
lean_closure_set(v___f_947_, 3, v_source_943_);
lean_closure_set(v___f_947_, 4, v_boundSorts_939_);
lean_closure_set(v___f_947_, 5, v_introductionTemplates_938_);
lean_closure_set(v___f_947_, 6, v_value_942_);
v___x_948_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_948_, 0, v___x_946_);
v___x_949_ = 0;
v___x_950_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg(v_type_941_, v___x_948_, v___f_947_, v___x_949_, v___x_949_, v_a_924_, v_a_925_, v_a_926_, v_a_927_, v_a_928_, v_a_929_, v_a_930_, v_a_931_, v_a_932_, v_a_933_, v_a_934_);
return v___x_950_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___boxed(lean_object* v_rewrite_951_, lean_object* v_fact_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_){
_start:
{
lean_object* v_res_965_; 
v_res_965_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact(v_rewrite_951_, v_fact_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_, v_a_958_, v_a_959_, v_a_960_, v_a_961_, v_a_962_, v_a_963_);
lean_dec(v_a_963_);
lean_dec_ref(v_a_962_);
lean_dec(v_a_961_);
lean_dec_ref(v_a_960_);
lean_dec(v_a_959_);
lean_dec_ref(v_a_958_);
lean_dec(v_a_957_);
lean_dec_ref(v_a_956_);
lean_dec(v_a_955_);
lean_dec(v_a_954_);
lean_dec_ref(v_a_953_);
return v_res_965_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1(lean_object* v_cls_966_, lean_object* v_msg_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_){
_start:
{
lean_object* v___x_980_; 
v___x_980_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(v_cls_966_, v_msg_967_, v___y_975_, v___y_976_, v___y_977_, v___y_978_);
return v___x_980_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___boxed(lean_object* v_cls_981_, lean_object* v_msg_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_){
_start:
{
lean_object* v_res_995_; 
v_res_995_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1(v_cls_981_, v_msg_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_);
lean_dec(v___y_993_);
lean_dec_ref(v___y_992_);
lean_dec(v___y_991_);
lean_dec_ref(v___y_990_);
lean_dec(v___y_989_);
lean_dec_ref(v___y_988_);
lean_dec(v___y_987_);
lean_dec_ref(v___y_986_);
lean_dec(v___y_985_);
lean_dec(v___y_984_);
lean_dec_ref(v___y_983_);
return v_res_995_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; 
v___x_996_ = lean_unsigned_to_nat(32u);
v___x_997_ = lean_mk_empty_array_with_capacity(v___x_996_);
v___x_998_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_998_, 0, v___x_997_);
return v___x_998_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; 
v___x_999_ = ((size_t)5ULL);
v___x_1000_ = lean_unsigned_to_nat(0u);
v___x_1001_ = lean_unsigned_to_nat(32u);
v___x_1002_ = lean_mk_empty_array_with_capacity(v___x_1001_);
v___x_1003_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0);
v___x_1004_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1004_, 0, v___x_1003_);
lean_ctor_set(v___x_1004_, 1, v___x_1002_);
lean_ctor_set(v___x_1004_, 2, v___x_1000_);
lean_ctor_set(v___x_1004_, 3, v___x_1000_);
lean_ctor_set_usize(v___x_1004_, 4, v___x_999_);
return v___x_1004_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(lean_object* v___y_1005_){
_start:
{
lean_object* v___x_1007_; lean_object* v_traceState_1008_; lean_object* v_traces_1009_; lean_object* v___x_1010_; lean_object* v_traceState_1011_; lean_object* v_env_1012_; lean_object* v_nextMacroScope_1013_; lean_object* v_ngen_1014_; lean_object* v_auxDeclNGen_1015_; lean_object* v_cache_1016_; lean_object* v_recordedDeps_1017_; lean_object* v_messages_1018_; lean_object* v_infoState_1019_; lean_object* v_snapshotTasks_1020_; lean_object* v___x_1022_; uint8_t v_isShared_1023_; uint8_t v_isSharedCheck_1039_; 
v___x_1007_ = lean_st_ref_get(v___y_1005_);
v_traceState_1008_ = lean_ctor_get(v___x_1007_, 4);
lean_inc_ref(v_traceState_1008_);
lean_dec(v___x_1007_);
v_traces_1009_ = lean_ctor_get(v_traceState_1008_, 0);
lean_inc_ref(v_traces_1009_);
lean_dec_ref(v_traceState_1008_);
v___x_1010_ = lean_st_ref_take(v___y_1005_);
v_traceState_1011_ = lean_ctor_get(v___x_1010_, 4);
v_env_1012_ = lean_ctor_get(v___x_1010_, 0);
v_nextMacroScope_1013_ = lean_ctor_get(v___x_1010_, 1);
v_ngen_1014_ = lean_ctor_get(v___x_1010_, 2);
v_auxDeclNGen_1015_ = lean_ctor_get(v___x_1010_, 3);
v_cache_1016_ = lean_ctor_get(v___x_1010_, 5);
v_recordedDeps_1017_ = lean_ctor_get(v___x_1010_, 6);
v_messages_1018_ = lean_ctor_get(v___x_1010_, 7);
v_infoState_1019_ = lean_ctor_get(v___x_1010_, 8);
v_snapshotTasks_1020_ = lean_ctor_get(v___x_1010_, 9);
v_isSharedCheck_1039_ = !lean_is_exclusive(v___x_1010_);
if (v_isSharedCheck_1039_ == 0)
{
v___x_1022_ = v___x_1010_;
v_isShared_1023_ = v_isSharedCheck_1039_;
goto v_resetjp_1021_;
}
else
{
lean_inc(v_snapshotTasks_1020_);
lean_inc(v_infoState_1019_);
lean_inc(v_messages_1018_);
lean_inc(v_recordedDeps_1017_);
lean_inc(v_cache_1016_);
lean_inc(v_traceState_1011_);
lean_inc(v_auxDeclNGen_1015_);
lean_inc(v_ngen_1014_);
lean_inc(v_nextMacroScope_1013_);
lean_inc(v_env_1012_);
lean_dec(v___x_1010_);
v___x_1022_ = lean_box(0);
v_isShared_1023_ = v_isSharedCheck_1039_;
goto v_resetjp_1021_;
}
v_resetjp_1021_:
{
uint64_t v_tid_1024_; lean_object* v___x_1026_; uint8_t v_isShared_1027_; uint8_t v_isSharedCheck_1037_; 
v_tid_1024_ = lean_ctor_get_uint64(v_traceState_1011_, sizeof(void*)*1);
v_isSharedCheck_1037_ = !lean_is_exclusive(v_traceState_1011_);
if (v_isSharedCheck_1037_ == 0)
{
lean_object* v_unused_1038_; 
v_unused_1038_ = lean_ctor_get(v_traceState_1011_, 0);
lean_dec(v_unused_1038_);
v___x_1026_ = v_traceState_1011_;
v_isShared_1027_ = v_isSharedCheck_1037_;
goto v_resetjp_1025_;
}
else
{
lean_dec(v_traceState_1011_);
v___x_1026_ = lean_box(0);
v_isShared_1027_ = v_isSharedCheck_1037_;
goto v_resetjp_1025_;
}
v_resetjp_1025_:
{
lean_object* v___x_1028_; lean_object* v___x_1030_; 
v___x_1028_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1);
if (v_isShared_1027_ == 0)
{
lean_ctor_set(v___x_1026_, 0, v___x_1028_);
v___x_1030_ = v___x_1026_;
goto v_reusejp_1029_;
}
else
{
lean_object* v_reuseFailAlloc_1036_; 
v_reuseFailAlloc_1036_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1036_, 0, v___x_1028_);
lean_ctor_set_uint64(v_reuseFailAlloc_1036_, sizeof(void*)*1, v_tid_1024_);
v___x_1030_ = v_reuseFailAlloc_1036_;
goto v_reusejp_1029_;
}
v_reusejp_1029_:
{
lean_object* v___x_1032_; 
if (v_isShared_1023_ == 0)
{
lean_ctor_set(v___x_1022_, 4, v___x_1030_);
v___x_1032_ = v___x_1022_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1035_; 
v_reuseFailAlloc_1035_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1035_, 0, v_env_1012_);
lean_ctor_set(v_reuseFailAlloc_1035_, 1, v_nextMacroScope_1013_);
lean_ctor_set(v_reuseFailAlloc_1035_, 2, v_ngen_1014_);
lean_ctor_set(v_reuseFailAlloc_1035_, 3, v_auxDeclNGen_1015_);
lean_ctor_set(v_reuseFailAlloc_1035_, 4, v___x_1030_);
lean_ctor_set(v_reuseFailAlloc_1035_, 5, v_cache_1016_);
lean_ctor_set(v_reuseFailAlloc_1035_, 6, v_recordedDeps_1017_);
lean_ctor_set(v_reuseFailAlloc_1035_, 7, v_messages_1018_);
lean_ctor_set(v_reuseFailAlloc_1035_, 8, v_infoState_1019_);
lean_ctor_set(v_reuseFailAlloc_1035_, 9, v_snapshotTasks_1020_);
v___x_1032_ = v_reuseFailAlloc_1035_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; 
v___x_1033_ = lean_st_ref_put(v___y_1005_, v___x_1032_);
v___x_1034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1034_, 0, v_traces_1009_);
return v___x_1034_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___boxed(lean_object* v___y_1040_, lean_object* v___y_1041_){
_start:
{
lean_object* v_res_1042_; 
v_res_1042_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_1040_);
lean_dec(v___y_1040_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1(lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_){
_start:
{
lean_object* v___x_1055_; 
v___x_1055_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_1053_);
return v___x_1055_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___boxed(lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_){
_start:
{
lean_object* v_res_1068_; 
v_res_1068_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1(v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_);
lean_dec(v___y_1066_);
lean_dec_ref(v___y_1065_);
lean_dec(v___y_1064_);
lean_dec_ref(v___y_1063_);
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
lean_dec(v___y_1060_);
lean_dec_ref(v___y_1059_);
lean_dec(v___y_1058_);
lean_dec(v___y_1057_);
lean_dec_ref(v___y_1056_);
return v_res_1068_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(lean_object* v_opts_1069_, lean_object* v_opt_1070_){
_start:
{
lean_object* v_name_1071_; lean_object* v_defValue_1072_; lean_object* v_map_1073_; lean_object* v___x_1074_; 
v_name_1071_ = lean_ctor_get(v_opt_1070_, 0);
v_defValue_1072_ = lean_ctor_get(v_opt_1070_, 1);
v_map_1073_ = lean_ctor_get(v_opts_1069_, 0);
v___x_1074_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1073_, v_name_1071_);
if (lean_obj_tag(v___x_1074_) == 0)
{
uint8_t v___x_1075_; 
v___x_1075_ = lean_unbox(v_defValue_1072_);
return v___x_1075_;
}
else
{
lean_object* v_val_1076_; 
v_val_1076_ = lean_ctor_get(v___x_1074_, 0);
lean_inc(v_val_1076_);
lean_dec_ref_known(v___x_1074_, 1);
if (lean_obj_tag(v_val_1076_) == 1)
{
uint8_t v_v_1077_; 
v_v_1077_ = lean_ctor_get_uint8(v_val_1076_, 0);
lean_dec_ref_known(v_val_1076_, 0);
return v_v_1077_;
}
else
{
uint8_t v___x_1078_; 
lean_dec(v_val_1076_);
v___x_1078_ = lean_unbox(v_defValue_1072_);
return v___x_1078_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2___boxed(lean_object* v_opts_1079_, lean_object* v_opt_1080_){
_start:
{
uint8_t v_res_1081_; lean_object* v_r_1082_; 
v_res_1081_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1079_, v_opt_1080_);
lean_dec_ref(v_opt_1080_);
lean_dec_ref(v_opts_1079_);
v_r_1082_ = lean_box(v_res_1081_);
return v_r_1082_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1084_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__0));
v___x_1085_ = l_Lean_stringToMessageData(v___x_1084_);
return v___x_1085_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0(lean_object* v_x_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_){
_start:
{
lean_object* v___x_1099_; lean_object* v___x_1100_; 
v___x_1099_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1);
v___x_1100_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1100_, 0, v___x_1099_);
return v___x_1100_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___boxed(lean_object* v_x_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_){
_start:
{
lean_object* v_res_1114_; 
v_res_1114_ = l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0(v_x_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_);
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
lean_dec(v___y_1110_);
lean_dec_ref(v___y_1109_);
lean_dec(v___y_1108_);
lean_dec_ref(v___y_1107_);
lean_dec(v___y_1106_);
lean_dec_ref(v___y_1105_);
lean_dec(v___y_1104_);
lean_dec(v___y_1103_);
lean_dec_ref(v___y_1102_);
lean_dec_ref(v_x_1101_);
return v_res_1114_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0(lean_object* v_dsimpMethods_1115_, lean_object* v_dsimpConfig_1116_, lean_object* v_simpMethods_1117_, lean_object* v_simpConfig_1118_, lean_object* v_type_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_){
_start:
{
uint8_t v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; 
v___x_1132_ = 0;
v___x_1133_ = lean_box(0);
v___x_1134_ = lean_box(6);
lean_inc_ref(v_type_1119_);
v___x_1135_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1135_, 0, v___x_1133_);
lean_ctor_set(v___x_1135_, 1, v_type_1119_);
lean_ctor_set(v___x_1135_, 2, v_type_1119_);
lean_ctor_set(v___x_1135_, 3, v___x_1134_);
v___x_1136_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(v___x_1132_, v_dsimpMethods_1115_, v_dsimpConfig_1116_, v___x_1135_, v___y_1121_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_);
if (lean_obj_tag(v___x_1136_) == 0)
{
lean_object* v_a_1137_; lean_object* v_type_1138_; uint8_t v___x_1139_; lean_object* v___x_1140_; 
v_a_1137_ = lean_ctor_get(v___x_1136_, 0);
lean_inc(v_a_1137_);
lean_dec_ref_known(v___x_1136_, 1);
v_type_1138_ = lean_ctor_get(v_a_1137_, 1);
lean_inc_ref_n(v_type_1138_, 2);
lean_dec(v_a_1137_);
v___x_1139_ = 0;
v___x_1140_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg(v___x_1139_, v_simpMethods_1117_, v_simpConfig_1118_, v_type_1138_, v___y_1121_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_);
if (lean_obj_tag(v___x_1140_) == 0)
{
lean_object* v_a_1141_; lean_object* v___x_1143_; uint8_t v_isShared_1144_; uint8_t v_isSharedCheck_1157_; 
v_a_1141_ = lean_ctor_get(v___x_1140_, 0);
v_isSharedCheck_1157_ = !lean_is_exclusive(v___x_1140_);
if (v_isSharedCheck_1157_ == 0)
{
v___x_1143_ = v___x_1140_;
v_isShared_1144_ = v_isSharedCheck_1157_;
goto v_resetjp_1142_;
}
else
{
lean_inc(v_a_1141_);
lean_dec(v___x_1140_);
v___x_1143_ = lean_box(0);
v_isShared_1144_ = v_isSharedCheck_1157_;
goto v_resetjp_1142_;
}
v_resetjp_1142_:
{
if (lean_obj_tag(v_a_1141_) == 0)
{
lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1148_; 
lean_dec_ref_known(v_a_1141_, 0);
v___x_1145_ = lean_box(0);
lean_inc_ref(v_type_1138_);
v___x_1146_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1146_, 0, v_type_1138_);
lean_ctor_set(v___x_1146_, 1, v_type_1138_);
lean_ctor_set(v___x_1146_, 2, v___x_1145_);
if (v_isShared_1144_ == 0)
{
lean_ctor_set(v___x_1143_, 0, v___x_1146_);
v___x_1148_ = v___x_1143_;
goto v_reusejp_1147_;
}
else
{
lean_object* v_reuseFailAlloc_1149_; 
v_reuseFailAlloc_1149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1149_, 0, v___x_1146_);
v___x_1148_ = v_reuseFailAlloc_1149_;
goto v_reusejp_1147_;
}
v_reusejp_1147_:
{
return v___x_1148_;
}
}
else
{
lean_object* v_e_x27_1150_; lean_object* v_proof_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1155_; 
v_e_x27_1150_ = lean_ctor_get(v_a_1141_, 0);
lean_inc_ref(v_e_x27_1150_);
v_proof_1151_ = lean_ctor_get(v_a_1141_, 1);
lean_inc_ref(v_proof_1151_);
lean_dec_ref_known(v_a_1141_, 2);
v___x_1152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1152_, 0, v_proof_1151_);
v___x_1153_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1153_, 0, v_type_1138_);
lean_ctor_set(v___x_1153_, 1, v_e_x27_1150_);
lean_ctor_set(v___x_1153_, 2, v___x_1152_);
if (v_isShared_1144_ == 0)
{
lean_ctor_set(v___x_1143_, 0, v___x_1153_);
v___x_1155_ = v___x_1143_;
goto v_reusejp_1154_;
}
else
{
lean_object* v_reuseFailAlloc_1156_; 
v_reuseFailAlloc_1156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1156_, 0, v___x_1153_);
v___x_1155_ = v_reuseFailAlloc_1156_;
goto v_reusejp_1154_;
}
v_reusejp_1154_:
{
return v___x_1155_;
}
}
}
}
else
{
lean_object* v_a_1158_; lean_object* v___x_1160_; uint8_t v_isShared_1161_; uint8_t v_isSharedCheck_1165_; 
lean_dec_ref(v_type_1138_);
v_a_1158_ = lean_ctor_get(v___x_1140_, 0);
v_isSharedCheck_1165_ = !lean_is_exclusive(v___x_1140_);
if (v_isSharedCheck_1165_ == 0)
{
v___x_1160_ = v___x_1140_;
v_isShared_1161_ = v_isSharedCheck_1165_;
goto v_resetjp_1159_;
}
else
{
lean_inc(v_a_1158_);
lean_dec(v___x_1140_);
v___x_1160_ = lean_box(0);
v_isShared_1161_ = v_isSharedCheck_1165_;
goto v_resetjp_1159_;
}
v_resetjp_1159_:
{
lean_object* v___x_1163_; 
if (v_isShared_1161_ == 0)
{
v___x_1163_ = v___x_1160_;
goto v_reusejp_1162_;
}
else
{
lean_object* v_reuseFailAlloc_1164_; 
v_reuseFailAlloc_1164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1164_, 0, v_a_1158_);
v___x_1163_ = v_reuseFailAlloc_1164_;
goto v_reusejp_1162_;
}
v_reusejp_1162_:
{
return v___x_1163_;
}
}
}
}
else
{
lean_object* v_a_1166_; lean_object* v___x_1168_; uint8_t v_isShared_1169_; uint8_t v_isSharedCheck_1173_; 
lean_dec_ref(v_simpConfig_1118_);
lean_dec_ref(v_simpMethods_1117_);
v_a_1166_ = lean_ctor_get(v___x_1136_, 0);
v_isSharedCheck_1173_ = !lean_is_exclusive(v___x_1136_);
if (v_isSharedCheck_1173_ == 0)
{
v___x_1168_ = v___x_1136_;
v_isShared_1169_ = v_isSharedCheck_1173_;
goto v_resetjp_1167_;
}
else
{
lean_inc(v_a_1166_);
lean_dec(v___x_1136_);
v___x_1168_ = lean_box(0);
v_isShared_1169_ = v_isSharedCheck_1173_;
goto v_resetjp_1167_;
}
v_resetjp_1167_:
{
lean_object* v___x_1171_; 
if (v_isShared_1169_ == 0)
{
v___x_1171_ = v___x_1168_;
goto v_reusejp_1170_;
}
else
{
lean_object* v_reuseFailAlloc_1172_; 
v_reuseFailAlloc_1172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1172_, 0, v_a_1166_);
v___x_1171_ = v_reuseFailAlloc_1172_;
goto v_reusejp_1170_;
}
v_reusejp_1170_:
{
return v___x_1171_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0___boxed(lean_object** _args){
lean_object* v_dsimpMethods_1174_ = _args[0];
lean_object* v_dsimpConfig_1175_ = _args[1];
lean_object* v_simpMethods_1176_ = _args[2];
lean_object* v_simpConfig_1177_ = _args[3];
lean_object* v_type_1178_ = _args[4];
lean_object* v___y_1179_ = _args[5];
lean_object* v___y_1180_ = _args[6];
lean_object* v___y_1181_ = _args[7];
lean_object* v___y_1182_ = _args[8];
lean_object* v___y_1183_ = _args[9];
lean_object* v___y_1184_ = _args[10];
lean_object* v___y_1185_ = _args[11];
lean_object* v___y_1186_ = _args[12];
lean_object* v___y_1187_ = _args[13];
lean_object* v___y_1188_ = _args[14];
lean_object* v___y_1189_ = _args[15];
lean_object* v___y_1190_ = _args[16];
_start:
{
lean_object* v_res_1191_; 
v_res_1191_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0(v_dsimpMethods_1174_, v_dsimpConfig_1175_, v_simpMethods_1176_, v_simpConfig_1177_, v_type_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
lean_dec(v___y_1189_);
lean_dec_ref(v___y_1188_);
lean_dec(v___y_1187_);
lean_dec_ref(v___y_1186_);
lean_dec(v___y_1185_);
lean_dec_ref(v___y_1184_);
lean_dec(v___y_1183_);
lean_dec_ref(v___y_1182_);
lean_dec(v___y_1181_);
lean_dec(v___y_1180_);
lean_dec_ref(v___y_1179_);
return v_res_1191_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(lean_object* v_dsimpMethods_1192_, lean_object* v_dsimpConfig_1193_, lean_object* v_simpMethods_1194_, lean_object* v_simpConfig_1195_, lean_object* v_as_1196_, size_t v_i_1197_, size_t v_stop_1198_, lean_object* v_b_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_){
_start:
{
lean_object* v_a_1213_; uint8_t v___x_1217_; 
v___x_1217_ = lean_usize_dec_eq(v_i_1197_, v_stop_1198_);
if (v___x_1217_ == 0)
{
lean_object* v___f_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; 
lean_inc_ref(v_simpConfig_1195_);
lean_inc_ref(v_simpMethods_1194_);
lean_inc_ref(v_dsimpConfig_1193_);
lean_inc_ref(v_dsimpMethods_1192_);
v___f_1218_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0___boxed), 17, 4);
lean_closure_set(v___f_1218_, 0, v_dsimpMethods_1192_);
lean_closure_set(v___f_1218_, 1, v_dsimpConfig_1193_);
lean_closure_set(v___f_1218_, 2, v_simpMethods_1194_);
lean_closure_set(v___f_1218_, 3, v_simpConfig_1195_);
v___x_1219_ = lean_array_uget_borrowed(v_as_1196_, v_i_1197_);
lean_inc(v___x_1219_);
v___x_1220_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact(v___f_1218_, v___x_1219_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_);
if (lean_obj_tag(v___x_1220_) == 0)
{
lean_object* v_a_1221_; 
v_a_1221_ = lean_ctor_get(v___x_1220_, 0);
lean_inc(v_a_1221_);
lean_dec_ref_known(v___x_1220_, 1);
if (lean_obj_tag(v_a_1221_) == 0)
{
v_a_1213_ = v_b_1199_;
goto v___jp_1212_;
}
else
{
lean_object* v_val_1222_; lean_object* v___x_1223_; 
v_val_1222_ = lean_ctor_get(v_a_1221_, 0);
lean_inc(v_val_1222_);
lean_dec_ref_known(v_a_1221_, 1);
v___x_1223_ = lean_array_push(v_b_1199_, v_val_1222_);
v_a_1213_ = v___x_1223_;
goto v___jp_1212_;
}
}
else
{
lean_object* v_a_1224_; lean_object* v___x_1226_; uint8_t v_isShared_1227_; uint8_t v_isSharedCheck_1231_; 
lean_dec_ref(v_b_1199_);
lean_dec_ref(v_simpConfig_1195_);
lean_dec_ref(v_simpMethods_1194_);
lean_dec_ref(v_dsimpConfig_1193_);
lean_dec_ref(v_dsimpMethods_1192_);
v_a_1224_ = lean_ctor_get(v___x_1220_, 0);
v_isSharedCheck_1231_ = !lean_is_exclusive(v___x_1220_);
if (v_isSharedCheck_1231_ == 0)
{
v___x_1226_ = v___x_1220_;
v_isShared_1227_ = v_isSharedCheck_1231_;
goto v_resetjp_1225_;
}
else
{
lean_inc(v_a_1224_);
lean_dec(v___x_1220_);
v___x_1226_ = lean_box(0);
v_isShared_1227_ = v_isSharedCheck_1231_;
goto v_resetjp_1225_;
}
v_resetjp_1225_:
{
lean_object* v___x_1229_; 
if (v_isShared_1227_ == 0)
{
v___x_1229_ = v___x_1226_;
goto v_reusejp_1228_;
}
else
{
lean_object* v_reuseFailAlloc_1230_; 
v_reuseFailAlloc_1230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1230_, 0, v_a_1224_);
v___x_1229_ = v_reuseFailAlloc_1230_;
goto v_reusejp_1228_;
}
v_reusejp_1228_:
{
return v___x_1229_;
}
}
}
}
else
{
lean_object* v___x_1232_; 
lean_dec_ref(v_simpConfig_1195_);
lean_dec_ref(v_simpMethods_1194_);
lean_dec_ref(v_dsimpConfig_1193_);
lean_dec_ref(v_dsimpMethods_1192_);
v___x_1232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1232_, 0, v_b_1199_);
return v___x_1232_;
}
v___jp_1212_:
{
size_t v___x_1214_; size_t v___x_1215_; 
v___x_1214_ = ((size_t)1ULL);
v___x_1215_ = lean_usize_add(v_i_1197_, v___x_1214_);
v_i_1197_ = v___x_1215_;
v_b_1199_ = v_a_1213_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___boxed(lean_object** _args){
lean_object* v_dsimpMethods_1233_ = _args[0];
lean_object* v_dsimpConfig_1234_ = _args[1];
lean_object* v_simpMethods_1235_ = _args[2];
lean_object* v_simpConfig_1236_ = _args[3];
lean_object* v_as_1237_ = _args[4];
lean_object* v_i_1238_ = _args[5];
lean_object* v_stop_1239_ = _args[6];
lean_object* v_b_1240_ = _args[7];
lean_object* v___y_1241_ = _args[8];
lean_object* v___y_1242_ = _args[9];
lean_object* v___y_1243_ = _args[10];
lean_object* v___y_1244_ = _args[11];
lean_object* v___y_1245_ = _args[12];
lean_object* v___y_1246_ = _args[13];
lean_object* v___y_1247_ = _args[14];
lean_object* v___y_1248_ = _args[15];
lean_object* v___y_1249_ = _args[16];
lean_object* v___y_1250_ = _args[17];
lean_object* v___y_1251_ = _args[18];
lean_object* v___y_1252_ = _args[19];
_start:
{
size_t v_i_boxed_1253_; size_t v_stop_boxed_1254_; lean_object* v_res_1255_; 
v_i_boxed_1253_ = lean_unbox_usize(v_i_1238_);
lean_dec(v_i_1238_);
v_stop_boxed_1254_ = lean_unbox_usize(v_stop_1239_);
lean_dec(v_stop_1239_);
v_res_1255_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(v_dsimpMethods_1233_, v_dsimpConfig_1234_, v_simpMethods_1235_, v_simpConfig_1236_, v_as_1237_, v_i_boxed_1253_, v_stop_boxed_1254_, v_b_1240_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_, v___y_1250_, v___y_1251_);
lean_dec(v___y_1251_);
lean_dec_ref(v___y_1250_);
lean_dec(v___y_1249_);
lean_dec_ref(v___y_1248_);
lean_dec(v___y_1247_);
lean_dec_ref(v___y_1246_);
lean_dec(v___y_1245_);
lean_dec_ref(v___y_1244_);
lean_dec(v___y_1243_);
lean_dec(v___y_1242_);
lean_dec_ref(v___y_1241_);
lean_dec_ref(v_as_1237_);
return v_res_1255_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0(lean_object* v_dsimpMethods_1258_, lean_object* v_dsimpConfig_1259_, lean_object* v_simpMethods_1260_, lean_object* v_simpConfig_1261_, lean_object* v_as_1262_, lean_object* v_start_1263_, lean_object* v_stop_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_){
_start:
{
lean_object* v___x_1277_; uint8_t v___x_1278_; 
v___x_1277_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0___closed__0));
v___x_1278_ = lean_nat_dec_lt(v_start_1263_, v_stop_1264_);
if (v___x_1278_ == 0)
{
lean_object* v___x_1279_; 
lean_dec_ref(v_simpConfig_1261_);
lean_dec_ref(v_simpMethods_1260_);
lean_dec_ref(v_dsimpConfig_1259_);
lean_dec_ref(v_dsimpMethods_1258_);
v___x_1279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1279_, 0, v___x_1277_);
return v___x_1279_;
}
else
{
lean_object* v___x_1280_; uint8_t v___x_1281_; 
v___x_1280_ = lean_array_get_size(v_as_1262_);
v___x_1281_ = lean_nat_dec_le(v_stop_1264_, v___x_1280_);
if (v___x_1281_ == 0)
{
uint8_t v___x_1282_; 
v___x_1282_ = lean_nat_dec_lt(v_start_1263_, v___x_1280_);
if (v___x_1282_ == 0)
{
lean_object* v___x_1283_; 
lean_dec_ref(v_simpConfig_1261_);
lean_dec_ref(v_simpMethods_1260_);
lean_dec_ref(v_dsimpConfig_1259_);
lean_dec_ref(v_dsimpMethods_1258_);
v___x_1283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1283_, 0, v___x_1277_);
return v___x_1283_;
}
else
{
size_t v___x_1284_; size_t v___x_1285_; lean_object* v___x_1286_; 
v___x_1284_ = lean_usize_of_nat(v_start_1263_);
v___x_1285_ = lean_usize_of_nat(v___x_1280_);
v___x_1286_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(v_dsimpMethods_1258_, v_dsimpConfig_1259_, v_simpMethods_1260_, v_simpConfig_1261_, v_as_1262_, v___x_1284_, v___x_1285_, v___x_1277_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_, v___y_1274_, v___y_1275_);
return v___x_1286_;
}
}
else
{
size_t v___x_1287_; size_t v___x_1288_; lean_object* v___x_1289_; 
v___x_1287_ = lean_usize_of_nat(v_start_1263_);
v___x_1288_ = lean_usize_of_nat(v_stop_1264_);
v___x_1289_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(v_dsimpMethods_1258_, v_dsimpConfig_1259_, v_simpMethods_1260_, v_simpConfig_1261_, v_as_1262_, v___x_1287_, v___x_1288_, v___x_1277_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_, v___y_1274_, v___y_1275_);
return v___x_1289_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0___boxed(lean_object** _args){
lean_object* v_dsimpMethods_1290_ = _args[0];
lean_object* v_dsimpConfig_1291_ = _args[1];
lean_object* v_simpMethods_1292_ = _args[2];
lean_object* v_simpConfig_1293_ = _args[3];
lean_object* v_as_1294_ = _args[4];
lean_object* v_start_1295_ = _args[5];
lean_object* v_stop_1296_ = _args[6];
lean_object* v___y_1297_ = _args[7];
lean_object* v___y_1298_ = _args[8];
lean_object* v___y_1299_ = _args[9];
lean_object* v___y_1300_ = _args[10];
lean_object* v___y_1301_ = _args[11];
lean_object* v___y_1302_ = _args[12];
lean_object* v___y_1303_ = _args[13];
lean_object* v___y_1304_ = _args[14];
lean_object* v___y_1305_ = _args[15];
lean_object* v___y_1306_ = _args[16];
lean_object* v___y_1307_ = _args[17];
lean_object* v___y_1308_ = _args[18];
_start:
{
lean_object* v_res_1309_; 
v_res_1309_ = l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0(v_dsimpMethods_1290_, v_dsimpConfig_1291_, v_simpMethods_1292_, v_simpConfig_1293_, v_as_1294_, v_start_1295_, v_stop_1296_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_);
lean_dec(v___y_1307_);
lean_dec_ref(v___y_1306_);
lean_dec(v___y_1305_);
lean_dec_ref(v___y_1304_);
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
lean_dec(v___y_1301_);
lean_dec_ref(v___y_1300_);
lean_dec(v___y_1299_);
lean_dec(v___y_1298_);
lean_dec_ref(v___y_1297_);
lean_dec(v_stop_1296_);
lean_dec(v_start_1295_);
lean_dec_ref(v_as_1294_);
return v_res_1309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1(lean_object* v_quantifiedFacts_1310_, lean_object* v_dsimpMethods_1311_, lean_object* v_dsimpConfig_1312_, lean_object* v_simpMethods_1313_, lean_object* v_simpConfig_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_){
_start:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1327_ = lean_unsigned_to_nat(0u);
v___x_1328_ = lean_array_get_size(v_quantifiedFacts_1310_);
v___x_1329_ = l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0(v_dsimpMethods_1311_, v_dsimpConfig_1312_, v_simpMethods_1313_, v_simpConfig_1314_, v_quantifiedFacts_1310_, v___x_1327_, v___x_1328_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
return v___x_1329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1___boxed(lean_object** _args){
lean_object* v_quantifiedFacts_1330_ = _args[0];
lean_object* v_dsimpMethods_1331_ = _args[1];
lean_object* v_dsimpConfig_1332_ = _args[2];
lean_object* v_simpMethods_1333_ = _args[3];
lean_object* v_simpConfig_1334_ = _args[4];
lean_object* v___y_1335_ = _args[5];
lean_object* v___y_1336_ = _args[6];
lean_object* v___y_1337_ = _args[7];
lean_object* v___y_1338_ = _args[8];
lean_object* v___y_1339_ = _args[9];
lean_object* v___y_1340_ = _args[10];
lean_object* v___y_1341_ = _args[11];
lean_object* v___y_1342_ = _args[12];
lean_object* v___y_1343_ = _args[13];
lean_object* v___y_1344_ = _args[14];
lean_object* v___y_1345_ = _args[15];
lean_object* v___y_1346_ = _args[16];
_start:
{
lean_object* v_res_1347_; 
v_res_1347_ = l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1(v_quantifiedFacts_1330_, v_dsimpMethods_1331_, v_dsimpConfig_1332_, v_simpMethods_1333_, v_simpConfig_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_);
lean_dec(v___y_1345_);
lean_dec_ref(v___y_1344_);
lean_dec(v___y_1343_);
lean_dec_ref(v___y_1342_);
lean_dec(v___y_1341_);
lean_dec_ref(v___y_1340_);
lean_dec(v___y_1339_);
lean_dec_ref(v___y_1338_);
lean_dec(v___y_1337_);
lean_dec(v___y_1336_);
lean_dec_ref(v___y_1335_);
lean_dec_ref(v_quantifiedFacts_1330_);
return v_res_1347_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(lean_object* v_x_1348_){
_start:
{
if (lean_obj_tag(v_x_1348_) == 0)
{
lean_object* v_a_1350_; lean_object* v___x_1352_; uint8_t v_isShared_1353_; uint8_t v_isSharedCheck_1357_; 
v_a_1350_ = lean_ctor_get(v_x_1348_, 0);
v_isSharedCheck_1357_ = !lean_is_exclusive(v_x_1348_);
if (v_isSharedCheck_1357_ == 0)
{
v___x_1352_ = v_x_1348_;
v_isShared_1353_ = v_isSharedCheck_1357_;
goto v_resetjp_1351_;
}
else
{
lean_inc(v_a_1350_);
lean_dec(v_x_1348_);
v___x_1352_ = lean_box(0);
v_isShared_1353_ = v_isSharedCheck_1357_;
goto v_resetjp_1351_;
}
v_resetjp_1351_:
{
lean_object* v___x_1355_; 
if (v_isShared_1353_ == 0)
{
lean_ctor_set_tag(v___x_1352_, 1);
v___x_1355_ = v___x_1352_;
goto v_reusejp_1354_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v_a_1350_);
v___x_1355_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1354_;
}
v_reusejp_1354_:
{
return v___x_1355_;
}
}
}
else
{
lean_object* v_a_1358_; lean_object* v___x_1360_; uint8_t v_isShared_1361_; uint8_t v_isSharedCheck_1365_; 
v_a_1358_ = lean_ctor_get(v_x_1348_, 0);
v_isSharedCheck_1365_ = !lean_is_exclusive(v_x_1348_);
if (v_isSharedCheck_1365_ == 0)
{
v___x_1360_ = v_x_1348_;
v_isShared_1361_ = v_isSharedCheck_1365_;
goto v_resetjp_1359_;
}
else
{
lean_inc(v_a_1358_);
lean_dec(v_x_1348_);
v___x_1360_ = lean_box(0);
v_isShared_1361_ = v_isSharedCheck_1365_;
goto v_resetjp_1359_;
}
v_resetjp_1359_:
{
lean_object* v___x_1363_; 
if (v_isShared_1361_ == 0)
{
lean_ctor_set_tag(v___x_1360_, 0);
v___x_1363_ = v___x_1360_;
goto v_reusejp_1362_;
}
else
{
lean_object* v_reuseFailAlloc_1364_; 
v_reuseFailAlloc_1364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1364_, 0, v_a_1358_);
v___x_1363_ = v_reuseFailAlloc_1364_;
goto v_reusejp_1362_;
}
v_reusejp_1362_:
{
return v___x_1363_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg___boxed(lean_object* v_x_1366_, lean_object* v___y_1367_){
_start:
{
lean_object* v_res_1368_; 
v_res_1368_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_x_1366_);
return v_res_1368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(lean_object* v_opts_1369_, lean_object* v_opt_1370_){
_start:
{
lean_object* v_name_1371_; lean_object* v_defValue_1372_; lean_object* v_map_1373_; lean_object* v___x_1374_; 
v_name_1371_ = lean_ctor_get(v_opt_1370_, 0);
v_defValue_1372_ = lean_ctor_get(v_opt_1370_, 1);
v_map_1373_ = lean_ctor_get(v_opts_1369_, 0);
v___x_1374_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1373_, v_name_1371_);
if (lean_obj_tag(v___x_1374_) == 0)
{
lean_inc(v_defValue_1372_);
return v_defValue_1372_;
}
else
{
lean_object* v_val_1375_; 
v_val_1375_ = lean_ctor_get(v___x_1374_, 0);
lean_inc(v_val_1375_);
lean_dec_ref_known(v___x_1374_, 1);
if (lean_obj_tag(v_val_1375_) == 3)
{
lean_object* v_v_1376_; 
v_v_1376_ = lean_ctor_get(v_val_1375_, 0);
lean_inc(v_v_1376_);
lean_dec_ref_known(v_val_1375_, 1);
return v_v_1376_;
}
else
{
lean_dec(v_val_1375_);
lean_inc(v_defValue_1372_);
return v_defValue_1372_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7___boxed(lean_object* v_opts_1377_, lean_object* v_opt_1378_){
_start:
{
lean_object* v_res_1379_; 
v_res_1379_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1377_, v_opt_1378_);
lean_dec_ref(v_opt_1378_);
lean_dec_ref(v_opts_1377_);
return v_res_1379_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6(lean_object* v_e_1380_){
_start:
{
if (lean_obj_tag(v_e_1380_) == 0)
{
uint8_t v___x_1381_; 
v___x_1381_ = 2;
return v___x_1381_;
}
else
{
uint8_t v___x_1382_; 
v___x_1382_ = 0;
return v___x_1382_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6___boxed(lean_object* v_e_1383_){
_start:
{
uint8_t v_res_1384_; lean_object* v_r_1385_; 
v_res_1384_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6(v_e_1383_);
lean_dec_ref(v_e_1383_);
v_r_1385_ = lean_box(v_res_1384_);
return v_r_1385_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5(size_t v_sz_1386_, size_t v_i_1387_, lean_object* v_bs_1388_){
_start:
{
uint8_t v___x_1389_; 
v___x_1389_ = lean_usize_dec_lt(v_i_1387_, v_sz_1386_);
if (v___x_1389_ == 0)
{
return v_bs_1388_;
}
else
{
lean_object* v_v_1390_; lean_object* v_msg_1391_; lean_object* v___x_1392_; lean_object* v_bs_x27_1393_; size_t v___x_1394_; size_t v___x_1395_; lean_object* v___x_1396_; 
v_v_1390_ = lean_array_uget_borrowed(v_bs_1388_, v_i_1387_);
v_msg_1391_ = lean_ctor_get(v_v_1390_, 1);
lean_inc_ref(v_msg_1391_);
v___x_1392_ = lean_unsigned_to_nat(0u);
v_bs_x27_1393_ = lean_array_uset(v_bs_1388_, v_i_1387_, v___x_1392_);
v___x_1394_ = ((size_t)1ULL);
v___x_1395_ = lean_usize_add(v_i_1387_, v___x_1394_);
v___x_1396_ = lean_array_uset(v_bs_x27_1393_, v_i_1387_, v_msg_1391_);
v_i_1387_ = v___x_1395_;
v_bs_1388_ = v___x_1396_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5___boxed(lean_object* v_sz_1398_, lean_object* v_i_1399_, lean_object* v_bs_1400_){
_start:
{
size_t v_sz_boxed_1401_; size_t v_i_boxed_1402_; lean_object* v_res_1403_; 
v_sz_boxed_1401_ = lean_unbox_usize(v_sz_1398_);
lean_dec(v_sz_1398_);
v_i_boxed_1402_ = lean_unbox_usize(v_i_1399_);
lean_dec(v_i_1399_);
v_res_1403_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5(v_sz_boxed_1401_, v_i_boxed_1402_, v_bs_1400_);
return v_res_1403_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(lean_object* v_oldTraces_1404_, lean_object* v_data_1405_, lean_object* v_ref_1406_, lean_object* v_msg_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_){
_start:
{
lean_object* v_toCold_1413_; lean_object* v_currRecDepth_1414_; lean_object* v_ref_1415_; uint16_t v_optionFlags_1416_; uint8_t v_suppressElabErrors_1417_; uint8_t v_checkDeprecated_1418_; uint8_t v_isRecordingDeps_1419_; lean_object* v_ref_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v_traceState_1423_; lean_object* v_traces_1424_; lean_object* v___x_1425_; size_t v_sz_1426_; size_t v___x_1427_; lean_object* v___x_1428_; lean_object* v_msg_1429_; lean_object* v___x_1430_; lean_object* v_a_1431_; lean_object* v___x_1433_; uint8_t v_isShared_1434_; uint8_t v_isSharedCheck_1469_; 
v_toCold_1413_ = lean_ctor_get(v___y_1410_, 0);
v_currRecDepth_1414_ = lean_ctor_get(v___y_1410_, 1);
v_ref_1415_ = lean_ctor_get(v___y_1410_, 2);
v_optionFlags_1416_ = lean_ctor_get_uint16(v___y_1410_, sizeof(void*)*3);
v_suppressElabErrors_1417_ = lean_ctor_get_uint8(v___y_1410_, sizeof(void*)*3 + 2);
v_checkDeprecated_1418_ = lean_ctor_get_uint8(v___y_1410_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1419_ = lean_ctor_get_uint8(v___y_1410_, sizeof(void*)*3 + 4);
v_ref_1420_ = l_Lean_replaceRef(v_ref_1406_, v_ref_1415_);
lean_inc(v_currRecDepth_1414_);
lean_inc_ref(v_toCold_1413_);
v___x_1421_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1421_, 0, v_toCold_1413_);
lean_ctor_set(v___x_1421_, 1, v_currRecDepth_1414_);
lean_ctor_set(v___x_1421_, 2, v_ref_1420_);
lean_ctor_set_uint16(v___x_1421_, sizeof(void*)*3, v_optionFlags_1416_);
lean_ctor_set_uint8(v___x_1421_, sizeof(void*)*3 + 2, v_suppressElabErrors_1417_);
lean_ctor_set_uint8(v___x_1421_, sizeof(void*)*3 + 3, v_checkDeprecated_1418_);
lean_ctor_set_uint8(v___x_1421_, sizeof(void*)*3 + 4, v_isRecordingDeps_1419_);
v___x_1422_ = lean_st_ref_get(v___y_1411_);
v_traceState_1423_ = lean_ctor_get(v___x_1422_, 4);
lean_inc_ref(v_traceState_1423_);
lean_dec(v___x_1422_);
v_traces_1424_ = lean_ctor_get(v_traceState_1423_, 0);
lean_inc_ref(v_traces_1424_);
lean_dec_ref(v_traceState_1423_);
v___x_1425_ = l_Lean_PersistentArray_toArray___redArg(v_traces_1424_);
lean_dec_ref(v_traces_1424_);
v_sz_1426_ = lean_array_size(v___x_1425_);
v___x_1427_ = ((size_t)0ULL);
v___x_1428_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5(v_sz_1426_, v___x_1427_, v___x_1425_);
v_msg_1429_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_1429_, 0, v_data_1405_);
lean_ctor_set(v_msg_1429_, 1, v_msg_1407_);
lean_ctor_set(v_msg_1429_, 2, v___x_1428_);
v___x_1430_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1_spec__1(v_msg_1429_, v___y_1408_, v___y_1409_, v___x_1421_, v___y_1411_);
lean_dec_ref_known(v___x_1421_, 3);
v_a_1431_ = lean_ctor_get(v___x_1430_, 0);
v_isSharedCheck_1469_ = !lean_is_exclusive(v___x_1430_);
if (v_isSharedCheck_1469_ == 0)
{
v___x_1433_ = v___x_1430_;
v_isShared_1434_ = v_isSharedCheck_1469_;
goto v_resetjp_1432_;
}
else
{
lean_inc(v_a_1431_);
lean_dec(v___x_1430_);
v___x_1433_ = lean_box(0);
v_isShared_1434_ = v_isSharedCheck_1469_;
goto v_resetjp_1432_;
}
v_resetjp_1432_:
{
lean_object* v___x_1435_; lean_object* v_traceState_1436_; lean_object* v_env_1437_; lean_object* v_nextMacroScope_1438_; lean_object* v_ngen_1439_; lean_object* v_auxDeclNGen_1440_; lean_object* v_cache_1441_; lean_object* v_recordedDeps_1442_; lean_object* v_messages_1443_; lean_object* v_infoState_1444_; lean_object* v_snapshotTasks_1445_; lean_object* v___x_1447_; uint8_t v_isShared_1448_; uint8_t v_isSharedCheck_1468_; 
v___x_1435_ = lean_st_ref_take(v___y_1411_);
v_traceState_1436_ = lean_ctor_get(v___x_1435_, 4);
v_env_1437_ = lean_ctor_get(v___x_1435_, 0);
v_nextMacroScope_1438_ = lean_ctor_get(v___x_1435_, 1);
v_ngen_1439_ = lean_ctor_get(v___x_1435_, 2);
v_auxDeclNGen_1440_ = lean_ctor_get(v___x_1435_, 3);
v_cache_1441_ = lean_ctor_get(v___x_1435_, 5);
v_recordedDeps_1442_ = lean_ctor_get(v___x_1435_, 6);
v_messages_1443_ = lean_ctor_get(v___x_1435_, 7);
v_infoState_1444_ = lean_ctor_get(v___x_1435_, 8);
v_snapshotTasks_1445_ = lean_ctor_get(v___x_1435_, 9);
v_isSharedCheck_1468_ = !lean_is_exclusive(v___x_1435_);
if (v_isSharedCheck_1468_ == 0)
{
v___x_1447_ = v___x_1435_;
v_isShared_1448_ = v_isSharedCheck_1468_;
goto v_resetjp_1446_;
}
else
{
lean_inc(v_snapshotTasks_1445_);
lean_inc(v_infoState_1444_);
lean_inc(v_messages_1443_);
lean_inc(v_recordedDeps_1442_);
lean_inc(v_cache_1441_);
lean_inc(v_traceState_1436_);
lean_inc(v_auxDeclNGen_1440_);
lean_inc(v_ngen_1439_);
lean_inc(v_nextMacroScope_1438_);
lean_inc(v_env_1437_);
lean_dec(v___x_1435_);
v___x_1447_ = lean_box(0);
v_isShared_1448_ = v_isSharedCheck_1468_;
goto v_resetjp_1446_;
}
v_resetjp_1446_:
{
uint64_t v_tid_1449_; lean_object* v___x_1451_; uint8_t v_isShared_1452_; uint8_t v_isSharedCheck_1466_; 
v_tid_1449_ = lean_ctor_get_uint64(v_traceState_1436_, sizeof(void*)*1);
v_isSharedCheck_1466_ = !lean_is_exclusive(v_traceState_1436_);
if (v_isSharedCheck_1466_ == 0)
{
lean_object* v_unused_1467_; 
v_unused_1467_ = lean_ctor_get(v_traceState_1436_, 0);
lean_dec(v_unused_1467_);
v___x_1451_ = v_traceState_1436_;
v_isShared_1452_ = v_isSharedCheck_1466_;
goto v_resetjp_1450_;
}
else
{
lean_dec(v_traceState_1436_);
v___x_1451_ = lean_box(0);
v_isShared_1452_ = v_isSharedCheck_1466_;
goto v_resetjp_1450_;
}
v_resetjp_1450_:
{
lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1457_; 
v___x_1453_ = lean_box(0);
v___x_1454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1454_, 0, v_ref_1406_);
lean_ctor_set(v___x_1454_, 1, v_a_1431_);
v___x_1455_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_1404_, v___x_1454_);
if (v_isShared_1452_ == 0)
{
lean_ctor_set(v___x_1451_, 0, v___x_1455_);
v___x_1457_ = v___x_1451_;
goto v_reusejp_1456_;
}
else
{
lean_object* v_reuseFailAlloc_1465_; 
v_reuseFailAlloc_1465_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1465_, 0, v___x_1455_);
lean_ctor_set_uint64(v_reuseFailAlloc_1465_, sizeof(void*)*1, v_tid_1449_);
v___x_1457_ = v_reuseFailAlloc_1465_;
goto v_reusejp_1456_;
}
v_reusejp_1456_:
{
lean_object* v___x_1459_; 
if (v_isShared_1448_ == 0)
{
lean_ctor_set(v___x_1447_, 4, v___x_1457_);
v___x_1459_ = v___x_1447_;
goto v_reusejp_1458_;
}
else
{
lean_object* v_reuseFailAlloc_1464_; 
v_reuseFailAlloc_1464_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1464_, 0, v_env_1437_);
lean_ctor_set(v_reuseFailAlloc_1464_, 1, v_nextMacroScope_1438_);
lean_ctor_set(v_reuseFailAlloc_1464_, 2, v_ngen_1439_);
lean_ctor_set(v_reuseFailAlloc_1464_, 3, v_auxDeclNGen_1440_);
lean_ctor_set(v_reuseFailAlloc_1464_, 4, v___x_1457_);
lean_ctor_set(v_reuseFailAlloc_1464_, 5, v_cache_1441_);
lean_ctor_set(v_reuseFailAlloc_1464_, 6, v_recordedDeps_1442_);
lean_ctor_set(v_reuseFailAlloc_1464_, 7, v_messages_1443_);
lean_ctor_set(v_reuseFailAlloc_1464_, 8, v_infoState_1444_);
lean_ctor_set(v_reuseFailAlloc_1464_, 9, v_snapshotTasks_1445_);
v___x_1459_ = v_reuseFailAlloc_1464_;
goto v_reusejp_1458_;
}
v_reusejp_1458_:
{
lean_object* v___x_1460_; lean_object* v___x_1462_; 
v___x_1460_ = lean_st_ref_put(v___y_1411_, v___x_1459_);
if (v_isShared_1434_ == 0)
{
lean_ctor_set(v___x_1433_, 0, v___x_1453_);
v___x_1462_ = v___x_1433_;
goto v_reusejp_1461_;
}
else
{
lean_object* v_reuseFailAlloc_1463_; 
v_reuseFailAlloc_1463_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1463_, 0, v___x_1453_);
v___x_1462_ = v_reuseFailAlloc_1463_;
goto v_reusejp_1461_;
}
v_reusejp_1461_:
{
return v___x_1462_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg___boxed(lean_object* v_oldTraces_1470_, lean_object* v_data_1471_, lean_object* v_ref_1472_, lean_object* v_msg_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_){
_start:
{
lean_object* v_res_1479_; 
v_res_1479_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(v_oldTraces_1470_, v_data_1471_, v_ref_1472_, v_msg_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_);
lean_dec(v___y_1477_);
lean_dec_ref(v___y_1476_);
lean_dec(v___y_1475_);
lean_dec_ref(v___y_1474_);
return v_res_1479_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1(void){
_start:
{
lean_object* v___x_1481_; lean_object* v___x_1482_; 
v___x_1481_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__0));
v___x_1482_ = l_Lean_stringToMessageData(v___x_1481_);
return v___x_1482_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__2(void){
_start:
{
lean_object* v___x_1483_; double v___x_1484_; 
v___x_1483_ = lean_unsigned_to_nat(1000u);
v___x_1484_ = lean_float_of_nat(v___x_1483_);
return v___x_1484_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(lean_object* v_cls_1485_, uint8_t v_collapsed_1486_, lean_object* v_tag_1487_, lean_object* v_opts_1488_, uint8_t v_clsEnabled_1489_, lean_object* v_oldTraces_1490_, lean_object* v_msg_1491_, lean_object* v_resStartStop_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_){
_start:
{
lean_object* v_fst_1505_; lean_object* v_snd_1506_; lean_object* v___y_1508_; lean_object* v___y_1509_; lean_object* v_data_1510_; lean_object* v_fst_1513_; lean_object* v_snd_1514_; lean_object* v___x_1515_; uint8_t v___x_1516_; lean_object* v___y_1518_; lean_object* v_a_1519_; uint8_t v___y_1534_; double v___y_1566_; 
v_fst_1505_ = lean_ctor_get(v_resStartStop_1492_, 0);
lean_inc(v_fst_1505_);
v_snd_1506_ = lean_ctor_get(v_resStartStop_1492_, 1);
lean_inc(v_snd_1506_);
lean_dec_ref(v_resStartStop_1492_);
v_fst_1513_ = lean_ctor_get(v_snd_1506_, 0);
lean_inc(v_fst_1513_);
v_snd_1514_ = lean_ctor_get(v_snd_1506_, 1);
lean_inc(v_snd_1514_);
lean_dec(v_snd_1506_);
v___x_1515_ = l_Lean_trace_profiler;
v___x_1516_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1488_, v___x_1515_);
if (v___x_1516_ == 0)
{
v___y_1534_ = v___x_1516_;
goto v___jp_1533_;
}
else
{
lean_object* v___x_1571_; uint8_t v___x_1572_; 
v___x_1571_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1572_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1488_, v___x_1571_);
if (v___x_1572_ == 0)
{
lean_object* v___x_1573_; lean_object* v___x_1574_; double v___x_1575_; double v___x_1576_; double v___x_1577_; 
v___x_1573_ = l_Lean_trace_profiler_threshold;
v___x_1574_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1488_, v___x_1573_);
v___x_1575_ = lean_float_of_nat(v___x_1574_);
lean_dec(v___x_1574_);
v___x_1576_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__2, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__2_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__2);
v___x_1577_ = lean_float_div(v___x_1575_, v___x_1576_);
v___y_1566_ = v___x_1577_;
goto v___jp_1565_;
}
else
{
lean_object* v___x_1578_; lean_object* v___x_1579_; double v___x_1580_; 
v___x_1578_ = l_Lean_trace_profiler_threshold;
v___x_1579_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1488_, v___x_1578_);
v___x_1580_ = lean_float_of_nat(v___x_1579_);
lean_dec(v___x_1579_);
v___y_1566_ = v___x_1580_;
goto v___jp_1565_;
}
}
v___jp_1507_:
{
lean_object* v___x_1511_; 
lean_inc(v___y_1508_);
v___x_1511_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(v_oldTraces_1490_, v_data_1510_, v___y_1508_, v___y_1509_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_);
if (lean_obj_tag(v___x_1511_) == 0)
{
lean_object* v___x_1512_; 
lean_dec_ref_known(v___x_1511_, 1);
v___x_1512_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_fst_1505_);
return v___x_1512_;
}
else
{
lean_dec(v_fst_1505_);
return v___x_1511_;
}
}
v___jp_1517_:
{
uint8_t v_result_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; double v___x_1523_; lean_object* v_data_1524_; 
v_result_1520_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6(v_fst_1505_);
v___x_1521_ = lean_box(v_result_1520_);
v___x_1522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1522_, 0, v___x_1521_);
v___x_1523_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0);
lean_inc_ref(v_tag_1487_);
lean_inc_ref(v___x_1522_);
lean_inc(v_cls_1485_);
v_data_1524_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1524_, 0, v_cls_1485_);
lean_ctor_set(v_data_1524_, 1, v___x_1522_);
lean_ctor_set(v_data_1524_, 2, v_tag_1487_);
lean_ctor_set_float(v_data_1524_, sizeof(void*)*3, v___x_1523_);
lean_ctor_set_float(v_data_1524_, sizeof(void*)*3 + 8, v___x_1523_);
lean_ctor_set_uint8(v_data_1524_, sizeof(void*)*3 + 16, v_collapsed_1486_);
if (v___x_1516_ == 0)
{
lean_dec_ref_known(v___x_1522_, 1);
lean_dec(v_snd_1514_);
lean_dec(v_fst_1513_);
lean_dec_ref(v_tag_1487_);
lean_dec(v_cls_1485_);
v___y_1508_ = v___y_1518_;
v___y_1509_ = v_a_1519_;
v_data_1510_ = v_data_1524_;
goto v___jp_1507_;
}
else
{
lean_object* v_data_1525_; double v___x_1526_; double v___x_1527_; 
lean_dec_ref_known(v_data_1524_, 3);
v_data_1525_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1525_, 0, v_cls_1485_);
lean_ctor_set(v_data_1525_, 1, v___x_1522_);
lean_ctor_set(v_data_1525_, 2, v_tag_1487_);
v___x_1526_ = lean_unbox_float(v_fst_1513_);
lean_dec(v_fst_1513_);
lean_ctor_set_float(v_data_1525_, sizeof(void*)*3, v___x_1526_);
v___x_1527_ = lean_unbox_float(v_snd_1514_);
lean_dec(v_snd_1514_);
lean_ctor_set_float(v_data_1525_, sizeof(void*)*3 + 8, v___x_1527_);
lean_ctor_set_uint8(v_data_1525_, sizeof(void*)*3 + 16, v_collapsed_1486_);
v___y_1508_ = v___y_1518_;
v___y_1509_ = v_a_1519_;
v_data_1510_ = v_data_1525_;
goto v___jp_1507_;
}
}
v___jp_1528_:
{
lean_object* v_ref_1529_; lean_object* v___x_1530_; 
v_ref_1529_ = lean_ctor_get(v___y_1502_, 2);
lean_inc(v___y_1503_);
lean_inc_ref(v___y_1502_);
lean_inc(v___y_1501_);
lean_inc_ref(v___y_1500_);
lean_inc(v___y_1499_);
lean_inc_ref(v___y_1498_);
lean_inc(v___y_1497_);
lean_inc_ref(v___y_1496_);
lean_inc(v___y_1495_);
lean_inc(v___y_1494_);
lean_inc_ref(v___y_1493_);
lean_inc(v_fst_1505_);
v___x_1530_ = lean_apply_13(v_msg_1491_, v_fst_1505_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_, lean_box(0));
if (lean_obj_tag(v___x_1530_) == 0)
{
lean_object* v_a_1531_; 
v_a_1531_ = lean_ctor_get(v___x_1530_, 0);
lean_inc(v_a_1531_);
lean_dec_ref_known(v___x_1530_, 1);
v___y_1518_ = v_ref_1529_;
v_a_1519_ = v_a_1531_;
goto v___jp_1517_;
}
else
{
lean_object* v___x_1532_; 
lean_dec_ref_known(v___x_1530_, 1);
v___x_1532_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1);
v___y_1518_ = v_ref_1529_;
v_a_1519_ = v___x_1532_;
goto v___jp_1517_;
}
}
v___jp_1533_:
{
if (v_clsEnabled_1489_ == 0)
{
if (v___y_1534_ == 0)
{
lean_object* v___x_1535_; lean_object* v_traceState_1536_; lean_object* v_env_1537_; lean_object* v_nextMacroScope_1538_; lean_object* v_ngen_1539_; lean_object* v_auxDeclNGen_1540_; lean_object* v_cache_1541_; lean_object* v_recordedDeps_1542_; lean_object* v_messages_1543_; lean_object* v_infoState_1544_; lean_object* v_snapshotTasks_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1564_; 
lean_dec(v_snd_1514_);
lean_dec(v_fst_1513_);
lean_dec_ref(v_msg_1491_);
lean_dec_ref(v_tag_1487_);
lean_dec(v_cls_1485_);
v___x_1535_ = lean_st_ref_take(v___y_1503_);
v_traceState_1536_ = lean_ctor_get(v___x_1535_, 4);
v_env_1537_ = lean_ctor_get(v___x_1535_, 0);
v_nextMacroScope_1538_ = lean_ctor_get(v___x_1535_, 1);
v_ngen_1539_ = lean_ctor_get(v___x_1535_, 2);
v_auxDeclNGen_1540_ = lean_ctor_get(v___x_1535_, 3);
v_cache_1541_ = lean_ctor_get(v___x_1535_, 5);
v_recordedDeps_1542_ = lean_ctor_get(v___x_1535_, 6);
v_messages_1543_ = lean_ctor_get(v___x_1535_, 7);
v_infoState_1544_ = lean_ctor_get(v___x_1535_, 8);
v_snapshotTasks_1545_ = lean_ctor_get(v___x_1535_, 9);
v_isSharedCheck_1564_ = !lean_is_exclusive(v___x_1535_);
if (v_isSharedCheck_1564_ == 0)
{
v___x_1547_ = v___x_1535_;
v_isShared_1548_ = v_isSharedCheck_1564_;
goto v_resetjp_1546_;
}
else
{
lean_inc(v_snapshotTasks_1545_);
lean_inc(v_infoState_1544_);
lean_inc(v_messages_1543_);
lean_inc(v_recordedDeps_1542_);
lean_inc(v_cache_1541_);
lean_inc(v_traceState_1536_);
lean_inc(v_auxDeclNGen_1540_);
lean_inc(v_ngen_1539_);
lean_inc(v_nextMacroScope_1538_);
lean_inc(v_env_1537_);
lean_dec(v___x_1535_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1564_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
uint64_t v_tid_1549_; lean_object* v_traces_1550_; lean_object* v___x_1552_; uint8_t v_isShared_1553_; uint8_t v_isSharedCheck_1563_; 
v_tid_1549_ = lean_ctor_get_uint64(v_traceState_1536_, sizeof(void*)*1);
v_traces_1550_ = lean_ctor_get(v_traceState_1536_, 0);
v_isSharedCheck_1563_ = !lean_is_exclusive(v_traceState_1536_);
if (v_isSharedCheck_1563_ == 0)
{
v___x_1552_ = v_traceState_1536_;
v_isShared_1553_ = v_isSharedCheck_1563_;
goto v_resetjp_1551_;
}
else
{
lean_inc(v_traces_1550_);
lean_dec(v_traceState_1536_);
v___x_1552_ = lean_box(0);
v_isShared_1553_ = v_isSharedCheck_1563_;
goto v_resetjp_1551_;
}
v_resetjp_1551_:
{
lean_object* v___x_1554_; lean_object* v___x_1556_; 
v___x_1554_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1490_, v_traces_1550_);
lean_dec_ref(v_traces_1550_);
if (v_isShared_1553_ == 0)
{
lean_ctor_set(v___x_1552_, 0, v___x_1554_);
v___x_1556_ = v___x_1552_;
goto v_reusejp_1555_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v___x_1554_);
lean_ctor_set_uint64(v_reuseFailAlloc_1562_, sizeof(void*)*1, v_tid_1549_);
v___x_1556_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1555_;
}
v_reusejp_1555_:
{
lean_object* v___x_1558_; 
if (v_isShared_1548_ == 0)
{
lean_ctor_set(v___x_1547_, 4, v___x_1556_);
v___x_1558_ = v___x_1547_;
goto v_reusejp_1557_;
}
else
{
lean_object* v_reuseFailAlloc_1561_; 
v_reuseFailAlloc_1561_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1561_, 0, v_env_1537_);
lean_ctor_set(v_reuseFailAlloc_1561_, 1, v_nextMacroScope_1538_);
lean_ctor_set(v_reuseFailAlloc_1561_, 2, v_ngen_1539_);
lean_ctor_set(v_reuseFailAlloc_1561_, 3, v_auxDeclNGen_1540_);
lean_ctor_set(v_reuseFailAlloc_1561_, 4, v___x_1556_);
lean_ctor_set(v_reuseFailAlloc_1561_, 5, v_cache_1541_);
lean_ctor_set(v_reuseFailAlloc_1561_, 6, v_recordedDeps_1542_);
lean_ctor_set(v_reuseFailAlloc_1561_, 7, v_messages_1543_);
lean_ctor_set(v_reuseFailAlloc_1561_, 8, v_infoState_1544_);
lean_ctor_set(v_reuseFailAlloc_1561_, 9, v_snapshotTasks_1545_);
v___x_1558_ = v_reuseFailAlloc_1561_;
goto v_reusejp_1557_;
}
v_reusejp_1557_:
{
lean_object* v___x_1559_; lean_object* v___x_1560_; 
v___x_1559_ = lean_st_ref_put(v___y_1503_, v___x_1558_);
v___x_1560_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_fst_1505_);
return v___x_1560_;
}
}
}
}
}
else
{
goto v___jp_1528_;
}
}
else
{
goto v___jp_1528_;
}
}
v___jp_1565_:
{
double v___x_1567_; double v___x_1568_; double v___x_1569_; uint8_t v___x_1570_; 
v___x_1567_ = lean_unbox_float(v_snd_1514_);
v___x_1568_ = lean_unbox_float(v_fst_1513_);
v___x_1569_ = lean_float_sub(v___x_1567_, v___x_1568_);
v___x_1570_ = lean_float_decLt(v___y_1566_, v___x_1569_);
v___y_1534_ = v___x_1570_;
goto v___jp_1533_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___boxed(lean_object** _args){
lean_object* v_cls_1581_ = _args[0];
lean_object* v_collapsed_1582_ = _args[1];
lean_object* v_tag_1583_ = _args[2];
lean_object* v_opts_1584_ = _args[3];
lean_object* v_clsEnabled_1585_ = _args[4];
lean_object* v_oldTraces_1586_ = _args[5];
lean_object* v_msg_1587_ = _args[6];
lean_object* v_resStartStop_1588_ = _args[7];
lean_object* v___y_1589_ = _args[8];
lean_object* v___y_1590_ = _args[9];
lean_object* v___y_1591_ = _args[10];
lean_object* v___y_1592_ = _args[11];
lean_object* v___y_1593_ = _args[12];
lean_object* v___y_1594_ = _args[13];
lean_object* v___y_1595_ = _args[14];
lean_object* v___y_1596_ = _args[15];
lean_object* v___y_1597_ = _args[16];
lean_object* v___y_1598_ = _args[17];
lean_object* v___y_1599_ = _args[18];
lean_object* v___y_1600_ = _args[19];
_start:
{
uint8_t v_collapsed_boxed_1601_; uint8_t v_clsEnabled_boxed_1602_; lean_object* v_res_1603_; 
v_collapsed_boxed_1601_ = lean_unbox(v_collapsed_1582_);
v_clsEnabled_boxed_1602_ = lean_unbox(v_clsEnabled_1585_);
v_res_1603_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(v_cls_1581_, v_collapsed_boxed_1601_, v_tag_1583_, v_opts_1584_, v_clsEnabled_boxed_1602_, v_oldTraces_1586_, v_msg_1587_, v_resStartStop_1588_, v___y_1589_, v___y_1590_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_);
lean_dec(v___y_1599_);
lean_dec_ref(v___y_1598_);
lean_dec(v___y_1597_);
lean_dec_ref(v___y_1596_);
lean_dec(v___y_1595_);
lean_dec_ref(v___y_1594_);
lean_dec(v___y_1593_);
lean_dec_ref(v___y_1592_);
lean_dec(v___y_1591_);
lean_dec(v___y_1590_);
lean_dec_ref(v___y_1589_);
lean_dec_ref(v_opts_1584_);
return v_res_1603_;
}
}
static double _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1(void){
_start:
{
lean_object* v___x_1605_; double v___x_1606_; 
v___x_1605_ = lean_unsigned_to_nat(1000000000u);
v___x_1606_ = lean_float_of_nat(v___x_1605_);
return v___x_1606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers(lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_){
_start:
{
lean_object* v___f_1621_; lean_object* v___x_1622_; lean_object* v_eprBvProblem_1623_; lean_object* v_sortInfo_1624_; lean_object* v_sortMap_1625_; lean_object* v_predInfo_1626_; lean_object* v_funInfo_1627_; lean_object* v_groundFacts_1628_; lean_object* v_quantifiedFacts_1629_; lean_object* v_introduced_1630_; lean_object* v___x_1632_; uint8_t v_isShared_1633_; uint8_t v_isSharedCheck_1781_; 
v___f_1621_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__0));
v___x_1622_ = lean_st_ref_get(v_a_1610_);
v_eprBvProblem_1623_ = lean_ctor_get(v___x_1622_, 4);
lean_inc_ref(v_eprBvProblem_1623_);
lean_dec(v___x_1622_);
v_sortInfo_1624_ = lean_ctor_get(v_eprBvProblem_1623_, 0);
v_sortMap_1625_ = lean_ctor_get(v_eprBvProblem_1623_, 1);
v_predInfo_1626_ = lean_ctor_get(v_eprBvProblem_1623_, 2);
v_funInfo_1627_ = lean_ctor_get(v_eprBvProblem_1623_, 3);
v_groundFacts_1628_ = lean_ctor_get(v_eprBvProblem_1623_, 4);
v_quantifiedFacts_1629_ = lean_ctor_get(v_eprBvProblem_1623_, 5);
v_introduced_1630_ = lean_ctor_get(v_eprBvProblem_1623_, 6);
v_isSharedCheck_1781_ = !lean_is_exclusive(v_eprBvProblem_1623_);
if (v_isSharedCheck_1781_ == 0)
{
v___x_1632_ = v_eprBvProblem_1623_;
v_isShared_1633_ = v_isSharedCheck_1781_;
goto v_resetjp_1631_;
}
else
{
lean_inc(v_introduced_1630_);
lean_inc(v_quantifiedFacts_1629_);
lean_inc(v_groundFacts_1628_);
lean_inc(v_funInfo_1627_);
lean_inc(v_predInfo_1626_);
lean_inc(v_sortMap_1625_);
lean_inc(v_sortInfo_1624_);
lean_dec(v_eprBvProblem_1623_);
v___x_1632_ = lean_box(0);
v_isShared_1633_ = v_isSharedCheck_1781_;
goto v_resetjp_1631_;
}
v_resetjp_1631_:
{
lean_object* v_facts_1635_; lean_object* v___y_1636_; lean_object* v___x_1657_; lean_object* v___x_1658_; uint8_t v___x_1659_; 
v___x_1657_ = lean_array_get_size(v_quantifiedFacts_1629_);
v___x_1658_ = lean_unsigned_to_nat(0u);
v___x_1659_ = lean_nat_dec_eq(v___x_1657_, v___x_1658_);
if (v___x_1659_ == 0)
{
lean_object* v_toCold_1660_; lean_object* v_options_1661_; lean_object* v_inheritedTraceOptions_1662_; uint8_t v_hasTrace_1663_; lean_object* v___f_1664_; 
v_toCold_1660_ = lean_ctor_get(v_a_1618_, 0);
v_options_1661_ = lean_ctor_get(v_toCold_1660_, 2);
v_inheritedTraceOptions_1662_ = lean_ctor_get(v_toCold_1660_, 11);
v_hasTrace_1663_ = lean_ctor_get_uint8(v_options_1661_, sizeof(void*)*1);
v___f_1664_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1___boxed), 17, 1);
lean_closure_set(v___f_1664_, 0, v_quantifiedFacts_1629_);
if (v_hasTrace_1663_ == 0)
{
lean_object* v___x_1665_; 
v___x_1665_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v___f_1664_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_);
if (lean_obj_tag(v___x_1665_) == 0)
{
lean_object* v_a_1666_; 
v_a_1666_ = lean_ctor_get(v___x_1665_, 0);
lean_inc(v_a_1666_);
lean_dec_ref_known(v___x_1665_, 1);
v_facts_1635_ = v_a_1666_;
v___y_1636_ = v_a_1610_;
goto v___jp_1634_;
}
else
{
lean_object* v_a_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1674_; 
lean_del_object(v___x_1632_);
lean_dec_ref(v_introduced_1630_);
lean_dec_ref(v_groundFacts_1628_);
lean_dec_ref(v_funInfo_1627_);
lean_dec_ref(v_predInfo_1626_);
lean_dec_ref(v_sortMap_1625_);
lean_dec_ref(v_sortInfo_1624_);
v_a_1667_ = lean_ctor_get(v___x_1665_, 0);
v_isSharedCheck_1674_ = !lean_is_exclusive(v___x_1665_);
if (v_isSharedCheck_1674_ == 0)
{
v___x_1669_ = v___x_1665_;
v_isShared_1670_ = v_isSharedCheck_1674_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_a_1667_);
lean_dec(v___x_1665_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1674_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v___x_1672_; 
if (v_isShared_1670_ == 0)
{
v___x_1672_ = v___x_1669_;
goto v_reusejp_1671_;
}
else
{
lean_object* v_reuseFailAlloc_1673_; 
v_reuseFailAlloc_1673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1673_, 0, v_a_1667_);
v___x_1672_ = v_reuseFailAlloc_1673_;
goto v_reusejp_1671_;
}
v_reusejp_1671_:
{
return v___x_1672_;
}
}
}
}
else
{
lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; uint8_t v___x_1678_; lean_object* v___y_1680_; lean_object* v___y_1681_; lean_object* v_a_1682_; lean_object* v___y_1695_; lean_object* v___y_1696_; lean_object* v_a_1697_; 
v___x_1675_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8));
v___x_1676_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_1677_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11);
v___x_1678_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1662_, v_options_1661_, v___x_1677_);
if (v___x_1678_ == 0)
{
lean_object* v___x_1767_; uint8_t v___x_1768_; 
v___x_1767_ = l_Lean_trace_profiler;
v___x_1768_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_1661_, v___x_1767_);
if (v___x_1768_ == 0)
{
lean_object* v___x_1769_; 
v___x_1769_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v___f_1664_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_);
if (lean_obj_tag(v___x_1769_) == 0)
{
lean_object* v_a_1770_; 
v_a_1770_ = lean_ctor_get(v___x_1769_, 0);
lean_inc(v_a_1770_);
lean_dec_ref_known(v___x_1769_, 1);
v_facts_1635_ = v_a_1770_;
v___y_1636_ = v_a_1610_;
goto v___jp_1634_;
}
else
{
lean_object* v_a_1771_; lean_object* v___x_1773_; uint8_t v_isShared_1774_; uint8_t v_isSharedCheck_1778_; 
lean_del_object(v___x_1632_);
lean_dec_ref(v_introduced_1630_);
lean_dec_ref(v_groundFacts_1628_);
lean_dec_ref(v_funInfo_1627_);
lean_dec_ref(v_predInfo_1626_);
lean_dec_ref(v_sortMap_1625_);
lean_dec_ref(v_sortInfo_1624_);
v_a_1771_ = lean_ctor_get(v___x_1769_, 0);
v_isSharedCheck_1778_ = !lean_is_exclusive(v___x_1769_);
if (v_isSharedCheck_1778_ == 0)
{
v___x_1773_ = v___x_1769_;
v_isShared_1774_ = v_isSharedCheck_1778_;
goto v_resetjp_1772_;
}
else
{
lean_inc(v_a_1771_);
lean_dec(v___x_1769_);
v___x_1773_ = lean_box(0);
v_isShared_1774_ = v_isSharedCheck_1778_;
goto v_resetjp_1772_;
}
v_resetjp_1772_:
{
lean_object* v___x_1776_; 
if (v_isShared_1774_ == 0)
{
v___x_1776_ = v___x_1773_;
goto v_reusejp_1775_;
}
else
{
lean_object* v_reuseFailAlloc_1777_; 
v_reuseFailAlloc_1777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1777_, 0, v_a_1771_);
v___x_1776_ = v_reuseFailAlloc_1777_;
goto v_reusejp_1775_;
}
v_reusejp_1775_:
{
return v___x_1776_;
}
}
}
}
else
{
lean_del_object(v___x_1632_);
goto v___jp_1706_;
}
}
else
{
lean_del_object(v___x_1632_);
goto v___jp_1706_;
}
v___jp_1679_:
{
lean_object* v___x_1683_; double v___x_1684_; double v___x_1685_; double v___x_1686_; double v___x_1687_; double v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; 
v___x_1683_ = lean_io_mono_nanos_now();
v___x_1684_ = lean_float_of_nat(v___y_1681_);
lean_dec(v___y_1681_);
v___x_1685_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_1686_ = lean_float_div(v___x_1684_, v___x_1685_);
v___x_1687_ = lean_float_of_nat(v___x_1683_);
lean_dec(v___x_1683_);
v___x_1688_ = lean_float_div(v___x_1687_, v___x_1685_);
v___x_1689_ = lean_box_float(v___x_1686_);
v___x_1690_ = lean_box_float(v___x_1688_);
v___x_1691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1691_, 0, v___x_1689_);
lean_ctor_set(v___x_1691_, 1, v___x_1690_);
v___x_1692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1692_, 0, v_a_1682_);
lean_ctor_set(v___x_1692_, 1, v___x_1691_);
v___x_1693_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(v___x_1675_, v_hasTrace_1663_, v___x_1676_, v_options_1661_, v___x_1678_, v___y_1680_, v___f_1621_, v___x_1692_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_);
return v___x_1693_;
}
v___jp_1694_:
{
lean_object* v___x_1698_; double v___x_1699_; double v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; 
v___x_1698_ = lean_io_get_num_heartbeats();
v___x_1699_ = lean_float_of_nat(v___y_1696_);
lean_dec(v___y_1696_);
v___x_1700_ = lean_float_of_nat(v___x_1698_);
lean_dec(v___x_1698_);
v___x_1701_ = lean_box_float(v___x_1699_);
v___x_1702_ = lean_box_float(v___x_1700_);
v___x_1703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1703_, 0, v___x_1701_);
lean_ctor_set(v___x_1703_, 1, v___x_1702_);
v___x_1704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1704_, 0, v_a_1697_);
lean_ctor_set(v___x_1704_, 1, v___x_1703_);
v___x_1705_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(v___x_1675_, v_hasTrace_1663_, v___x_1676_, v_options_1661_, v___x_1678_, v___y_1695_, v___f_1621_, v___x_1704_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_);
return v___x_1705_;
}
v___jp_1706_:
{
lean_object* v___x_1707_; lean_object* v_a_1708_; lean_object* v___x_1709_; uint8_t v___x_1710_; 
v___x_1707_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v_a_1619_);
v_a_1708_ = lean_ctor_get(v___x_1707_, 0);
lean_inc(v_a_1708_);
lean_dec_ref(v___x_1707_);
v___x_1709_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1710_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_1661_, v___x_1709_);
if (v___x_1710_ == 0)
{
lean_object* v___x_1711_; lean_object* v___x_1712_; 
v___x_1711_ = lean_io_mono_nanos_now();
v___x_1712_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v___f_1664_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_);
if (lean_obj_tag(v___x_1712_) == 0)
{
lean_object* v_a_1713_; lean_object* v___x_1714_; lean_object* v_caches_1715_; lean_object* v_typeAnalysis_1716_; lean_object* v_target_1717_; lean_object* v_hypotheses_1718_; uint8_t v_didChange_1719_; lean_object* v___x_1721_; uint8_t v_isShared_1722_; uint8_t v_isSharedCheck_1729_; 
v_a_1713_ = lean_ctor_get(v___x_1712_, 0);
lean_inc(v_a_1713_);
lean_dec_ref_known(v___x_1712_, 1);
v___x_1714_ = lean_st_ref_take(v_a_1610_);
v_caches_1715_ = lean_ctor_get(v___x_1714_, 0);
v_typeAnalysis_1716_ = lean_ctor_get(v___x_1714_, 1);
v_target_1717_ = lean_ctor_get(v___x_1714_, 2);
v_hypotheses_1718_ = lean_ctor_get(v___x_1714_, 3);
v_didChange_1719_ = lean_ctor_get_uint8(v___x_1714_, sizeof(void*)*5);
v_isSharedCheck_1729_ = !lean_is_exclusive(v___x_1714_);
if (v_isSharedCheck_1729_ == 0)
{
lean_object* v_unused_1730_; 
v_unused_1730_ = lean_ctor_get(v___x_1714_, 4);
lean_dec(v_unused_1730_);
v___x_1721_ = v___x_1714_;
v_isShared_1722_ = v_isSharedCheck_1729_;
goto v_resetjp_1720_;
}
else
{
lean_inc(v_hypotheses_1718_);
lean_inc(v_target_1717_);
lean_inc(v_typeAnalysis_1716_);
lean_inc(v_caches_1715_);
lean_dec(v___x_1714_);
v___x_1721_ = lean_box(0);
v_isShared_1722_ = v_isSharedCheck_1729_;
goto v_resetjp_1720_;
}
v_resetjp_1720_:
{
lean_object* v___x_1723_; lean_object* v___x_1725_; 
v___x_1723_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1723_, 0, v_sortInfo_1624_);
lean_ctor_set(v___x_1723_, 1, v_sortMap_1625_);
lean_ctor_set(v___x_1723_, 2, v_predInfo_1626_);
lean_ctor_set(v___x_1723_, 3, v_funInfo_1627_);
lean_ctor_set(v___x_1723_, 4, v_groundFacts_1628_);
lean_ctor_set(v___x_1723_, 5, v_a_1713_);
lean_ctor_set(v___x_1723_, 6, v_introduced_1630_);
if (v_isShared_1722_ == 0)
{
lean_ctor_set(v___x_1721_, 4, v___x_1723_);
v___x_1725_ = v___x_1721_;
goto v_reusejp_1724_;
}
else
{
lean_object* v_reuseFailAlloc_1728_; 
v_reuseFailAlloc_1728_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1728_, 0, v_caches_1715_);
lean_ctor_set(v_reuseFailAlloc_1728_, 1, v_typeAnalysis_1716_);
lean_ctor_set(v_reuseFailAlloc_1728_, 2, v_target_1717_);
lean_ctor_set(v_reuseFailAlloc_1728_, 3, v_hypotheses_1718_);
lean_ctor_set(v_reuseFailAlloc_1728_, 4, v___x_1723_);
lean_ctor_set_uint8(v_reuseFailAlloc_1728_, sizeof(void*)*5, v_didChange_1719_);
v___x_1725_ = v_reuseFailAlloc_1728_;
goto v_reusejp_1724_;
}
v_reusejp_1724_:
{
lean_object* v___x_1726_; lean_object* v___x_1727_; 
v___x_1726_ = lean_st_ref_put(v_a_1610_, v___x_1725_);
v___x_1727_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__2));
v___y_1680_ = v_a_1708_;
v___y_1681_ = v___x_1711_;
v_a_1682_ = v___x_1727_;
goto v___jp_1679_;
}
}
}
else
{
lean_object* v_a_1731_; lean_object* v___x_1733_; uint8_t v_isShared_1734_; uint8_t v_isSharedCheck_1738_; 
lean_dec_ref(v_introduced_1630_);
lean_dec_ref(v_groundFacts_1628_);
lean_dec_ref(v_funInfo_1627_);
lean_dec_ref(v_predInfo_1626_);
lean_dec_ref(v_sortMap_1625_);
lean_dec_ref(v_sortInfo_1624_);
v_a_1731_ = lean_ctor_get(v___x_1712_, 0);
v_isSharedCheck_1738_ = !lean_is_exclusive(v___x_1712_);
if (v_isSharedCheck_1738_ == 0)
{
v___x_1733_ = v___x_1712_;
v_isShared_1734_ = v_isSharedCheck_1738_;
goto v_resetjp_1732_;
}
else
{
lean_inc(v_a_1731_);
lean_dec(v___x_1712_);
v___x_1733_ = lean_box(0);
v_isShared_1734_ = v_isSharedCheck_1738_;
goto v_resetjp_1732_;
}
v_resetjp_1732_:
{
lean_object* v___x_1736_; 
if (v_isShared_1734_ == 0)
{
lean_ctor_set_tag(v___x_1733_, 0);
v___x_1736_ = v___x_1733_;
goto v_reusejp_1735_;
}
else
{
lean_object* v_reuseFailAlloc_1737_; 
v_reuseFailAlloc_1737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1737_, 0, v_a_1731_);
v___x_1736_ = v_reuseFailAlloc_1737_;
goto v_reusejp_1735_;
}
v_reusejp_1735_:
{
v___y_1680_ = v_a_1708_;
v___y_1681_ = v___x_1711_;
v_a_1682_ = v___x_1736_;
goto v___jp_1679_;
}
}
}
}
else
{
lean_object* v___x_1739_; lean_object* v___x_1740_; 
v___x_1739_ = lean_io_get_num_heartbeats();
v___x_1740_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v___f_1664_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_);
if (lean_obj_tag(v___x_1740_) == 0)
{
lean_object* v_a_1741_; lean_object* v___x_1742_; lean_object* v_caches_1743_; lean_object* v_typeAnalysis_1744_; lean_object* v_target_1745_; lean_object* v_hypotheses_1746_; uint8_t v_didChange_1747_; lean_object* v___x_1749_; uint8_t v_isShared_1750_; uint8_t v_isSharedCheck_1757_; 
v_a_1741_ = lean_ctor_get(v___x_1740_, 0);
lean_inc(v_a_1741_);
lean_dec_ref_known(v___x_1740_, 1);
v___x_1742_ = lean_st_ref_take(v_a_1610_);
v_caches_1743_ = lean_ctor_get(v___x_1742_, 0);
v_typeAnalysis_1744_ = lean_ctor_get(v___x_1742_, 1);
v_target_1745_ = lean_ctor_get(v___x_1742_, 2);
v_hypotheses_1746_ = lean_ctor_get(v___x_1742_, 3);
v_didChange_1747_ = lean_ctor_get_uint8(v___x_1742_, sizeof(void*)*5);
v_isSharedCheck_1757_ = !lean_is_exclusive(v___x_1742_);
if (v_isSharedCheck_1757_ == 0)
{
lean_object* v_unused_1758_; 
v_unused_1758_ = lean_ctor_get(v___x_1742_, 4);
lean_dec(v_unused_1758_);
v___x_1749_ = v___x_1742_;
v_isShared_1750_ = v_isSharedCheck_1757_;
goto v_resetjp_1748_;
}
else
{
lean_inc(v_hypotheses_1746_);
lean_inc(v_target_1745_);
lean_inc(v_typeAnalysis_1744_);
lean_inc(v_caches_1743_);
lean_dec(v___x_1742_);
v___x_1749_ = lean_box(0);
v_isShared_1750_ = v_isSharedCheck_1757_;
goto v_resetjp_1748_;
}
v_resetjp_1748_:
{
lean_object* v___x_1751_; lean_object* v___x_1753_; 
v___x_1751_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1751_, 0, v_sortInfo_1624_);
lean_ctor_set(v___x_1751_, 1, v_sortMap_1625_);
lean_ctor_set(v___x_1751_, 2, v_predInfo_1626_);
lean_ctor_set(v___x_1751_, 3, v_funInfo_1627_);
lean_ctor_set(v___x_1751_, 4, v_groundFacts_1628_);
lean_ctor_set(v___x_1751_, 5, v_a_1741_);
lean_ctor_set(v___x_1751_, 6, v_introduced_1630_);
if (v_isShared_1750_ == 0)
{
lean_ctor_set(v___x_1749_, 4, v___x_1751_);
v___x_1753_ = v___x_1749_;
goto v_reusejp_1752_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v_caches_1743_);
lean_ctor_set(v_reuseFailAlloc_1756_, 1, v_typeAnalysis_1744_);
lean_ctor_set(v_reuseFailAlloc_1756_, 2, v_target_1745_);
lean_ctor_set(v_reuseFailAlloc_1756_, 3, v_hypotheses_1746_);
lean_ctor_set(v_reuseFailAlloc_1756_, 4, v___x_1751_);
lean_ctor_set_uint8(v_reuseFailAlloc_1756_, sizeof(void*)*5, v_didChange_1747_);
v___x_1753_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1752_;
}
v_reusejp_1752_:
{
lean_object* v___x_1754_; lean_object* v___x_1755_; 
v___x_1754_ = lean_st_ref_put(v_a_1610_, v___x_1753_);
v___x_1755_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__2));
v___y_1695_ = v_a_1708_;
v___y_1696_ = v___x_1739_;
v_a_1697_ = v___x_1755_;
goto v___jp_1694_;
}
}
}
else
{
lean_object* v_a_1759_; lean_object* v___x_1761_; uint8_t v_isShared_1762_; uint8_t v_isSharedCheck_1766_; 
lean_dec_ref(v_introduced_1630_);
lean_dec_ref(v_groundFacts_1628_);
lean_dec_ref(v_funInfo_1627_);
lean_dec_ref(v_predInfo_1626_);
lean_dec_ref(v_sortMap_1625_);
lean_dec_ref(v_sortInfo_1624_);
v_a_1759_ = lean_ctor_get(v___x_1740_, 0);
v_isSharedCheck_1766_ = !lean_is_exclusive(v___x_1740_);
if (v_isSharedCheck_1766_ == 0)
{
v___x_1761_ = v___x_1740_;
v_isShared_1762_ = v_isSharedCheck_1766_;
goto v_resetjp_1760_;
}
else
{
lean_inc(v_a_1759_);
lean_dec(v___x_1740_);
v___x_1761_ = lean_box(0);
v_isShared_1762_ = v_isSharedCheck_1766_;
goto v_resetjp_1760_;
}
v_resetjp_1760_:
{
lean_object* v___x_1764_; 
if (v_isShared_1762_ == 0)
{
lean_ctor_set_tag(v___x_1761_, 0);
v___x_1764_ = v___x_1761_;
goto v_reusejp_1763_;
}
else
{
lean_object* v_reuseFailAlloc_1765_; 
v_reuseFailAlloc_1765_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1765_, 0, v_a_1759_);
v___x_1764_ = v_reuseFailAlloc_1765_;
goto v_reusejp_1763_;
}
v_reusejp_1763_:
{
v___y_1695_ = v_a_1708_;
v___y_1696_ = v___x_1739_;
v_a_1697_ = v___x_1764_;
goto v___jp_1694_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1779_; lean_object* v___x_1780_; 
lean_del_object(v___x_1632_);
lean_dec_ref(v_introduced_1630_);
lean_dec_ref(v_quantifiedFacts_1629_);
lean_dec_ref(v_groundFacts_1628_);
lean_dec_ref(v_funInfo_1627_);
lean_dec_ref(v_predInfo_1626_);
lean_dec_ref(v_sortMap_1625_);
lean_dec_ref(v_sortInfo_1624_);
v___x_1779_ = lean_box(0);
v___x_1780_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1780_, 0, v___x_1779_);
return v___x_1780_;
}
v___jp_1634_:
{
lean_object* v___x_1637_; lean_object* v_caches_1638_; lean_object* v_typeAnalysis_1639_; lean_object* v_target_1640_; lean_object* v_hypotheses_1641_; uint8_t v_didChange_1642_; lean_object* v___x_1644_; uint8_t v_isShared_1645_; uint8_t v_isSharedCheck_1655_; 
v___x_1637_ = lean_st_ref_take(v___y_1636_);
v_caches_1638_ = lean_ctor_get(v___x_1637_, 0);
v_typeAnalysis_1639_ = lean_ctor_get(v___x_1637_, 1);
v_target_1640_ = lean_ctor_get(v___x_1637_, 2);
v_hypotheses_1641_ = lean_ctor_get(v___x_1637_, 3);
v_didChange_1642_ = lean_ctor_get_uint8(v___x_1637_, sizeof(void*)*5);
v_isSharedCheck_1655_ = !lean_is_exclusive(v___x_1637_);
if (v_isSharedCheck_1655_ == 0)
{
lean_object* v_unused_1656_; 
v_unused_1656_ = lean_ctor_get(v___x_1637_, 4);
lean_dec(v_unused_1656_);
v___x_1644_ = v___x_1637_;
v_isShared_1645_ = v_isSharedCheck_1655_;
goto v_resetjp_1643_;
}
else
{
lean_inc(v_hypotheses_1641_);
lean_inc(v_target_1640_);
lean_inc(v_typeAnalysis_1639_);
lean_inc(v_caches_1638_);
lean_dec(v___x_1637_);
v___x_1644_ = lean_box(0);
v_isShared_1645_ = v_isSharedCheck_1655_;
goto v_resetjp_1643_;
}
v_resetjp_1643_:
{
lean_object* v___x_1646_; lean_object* v___x_1648_; 
v___x_1646_ = lean_box(0);
if (v_isShared_1633_ == 0)
{
lean_ctor_set(v___x_1632_, 5, v_facts_1635_);
v___x_1648_ = v___x_1632_;
goto v_reusejp_1647_;
}
else
{
lean_object* v_reuseFailAlloc_1654_; 
v_reuseFailAlloc_1654_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_1654_, 0, v_sortInfo_1624_);
lean_ctor_set(v_reuseFailAlloc_1654_, 1, v_sortMap_1625_);
lean_ctor_set(v_reuseFailAlloc_1654_, 2, v_predInfo_1626_);
lean_ctor_set(v_reuseFailAlloc_1654_, 3, v_funInfo_1627_);
lean_ctor_set(v_reuseFailAlloc_1654_, 4, v_groundFacts_1628_);
lean_ctor_set(v_reuseFailAlloc_1654_, 5, v_facts_1635_);
lean_ctor_set(v_reuseFailAlloc_1654_, 6, v_introduced_1630_);
v___x_1648_ = v_reuseFailAlloc_1654_;
goto v_reusejp_1647_;
}
v_reusejp_1647_:
{
lean_object* v___x_1650_; 
if (v_isShared_1645_ == 0)
{
lean_ctor_set(v___x_1644_, 4, v___x_1648_);
v___x_1650_ = v___x_1644_;
goto v_reusejp_1649_;
}
else
{
lean_object* v_reuseFailAlloc_1653_; 
v_reuseFailAlloc_1653_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1653_, 0, v_caches_1638_);
lean_ctor_set(v_reuseFailAlloc_1653_, 1, v_typeAnalysis_1639_);
lean_ctor_set(v_reuseFailAlloc_1653_, 2, v_target_1640_);
lean_ctor_set(v_reuseFailAlloc_1653_, 3, v_hypotheses_1641_);
lean_ctor_set(v_reuseFailAlloc_1653_, 4, v___x_1648_);
lean_ctor_set_uint8(v_reuseFailAlloc_1653_, sizeof(void*)*5, v_didChange_1642_);
v___x_1650_ = v_reuseFailAlloc_1653_;
goto v_reusejp_1649_;
}
v_reusejp_1649_:
{
lean_object* v___x_1651_; lean_object* v___x_1652_; 
v___x_1651_ = lean_st_ref_put(v___y_1636_, v___x_1650_);
v___x_1652_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1652_, 0, v___x_1646_);
return v___x_1652_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___boxed(lean_object* v_a_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_, lean_object* v_a_1793_){
_start:
{
lean_object* v_res_1794_; 
v_res_1794_ = l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers(v_a_1782_, v_a_1783_, v_a_1784_, v_a_1785_, v_a_1786_, v_a_1787_, v_a_1788_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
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
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5(lean_object* v_00_u03b1_1795_, lean_object* v_x_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_){
_start:
{
lean_object* v___x_1809_; 
v___x_1809_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_x_1796_);
return v___x_1809_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1810_, lean_object* v_x_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_){
_start:
{
lean_object* v_res_1824_; 
v_res_1824_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5(v_00_u03b1_1810_, v_x_1811_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_, v___y_1820_, v___y_1821_, v___y_1822_);
lean_dec(v___y_1822_);
lean_dec_ref(v___y_1821_);
lean_dec(v___y_1820_);
lean_dec_ref(v___y_1819_);
lean_dec(v___y_1818_);
lean_dec_ref(v___y_1817_);
lean_dec(v___y_1816_);
lean_dec_ref(v___y_1815_);
lean_dec(v___y_1814_);
lean_dec(v___y_1813_);
lean_dec_ref(v___y_1812_);
return v_res_1824_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4(lean_object* v_oldTraces_1825_, lean_object* v_data_1826_, lean_object* v_ref_1827_, lean_object* v_msg_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_){
_start:
{
lean_object* v___x_1841_; 
v___x_1841_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(v_oldTraces_1825_, v_data_1826_, v_ref_1827_, v_msg_1828_, v___y_1836_, v___y_1837_, v___y_1838_, v___y_1839_);
return v___x_1841_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___boxed(lean_object* v_oldTraces_1842_, lean_object* v_data_1843_, lean_object* v_ref_1844_, lean_object* v_msg_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_){
_start:
{
lean_object* v_res_1858_; 
v_res_1858_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4(v_oldTraces_1842_, v_data_1843_, v_ref_1844_, v_msg_1845_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_, v___y_1851_, v___y_1852_, v___y_1853_, v___y_1854_, v___y_1855_, v___y_1856_);
lean_dec(v___y_1856_);
lean_dec_ref(v___y_1855_);
lean_dec(v___y_1854_);
lean_dec_ref(v___y_1853_);
lean_dec(v___y_1852_);
lean_dec_ref(v___y_1851_);
lean_dec(v___y_1850_);
lean_dec_ref(v___y_1849_);
lean_dec(v___y_1848_);
lean_dec(v___y_1847_);
lean_dec_ref(v___y_1846_);
return v_res_1858_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1860_; lean_object* v___x_1861_; 
v___x_1860_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__0));
v___x_1861_ = l_Lean_stringToMessageData(v___x_1860_);
return v___x_1861_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0(lean_object* v_name_1862_, lean_object* v_x_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_){
_start:
{
lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; 
v___x_1876_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1);
v___x_1877_ = l_Lean_MessageData_ofName(v_name_1862_);
v___x_1878_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1878_, 0, v___x_1876_);
lean_ctor_set(v___x_1878_, 1, v___x_1877_);
v___x_1879_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1879_, 0, v___x_1878_);
return v___x_1879_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed(lean_object* v_name_1880_, lean_object* v_x_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_){
_start:
{
lean_object* v_res_1894_; 
v_res_1894_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0(v_name_1880_, v_x_1881_, v___y_1882_, v___y_1883_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_, v___y_1891_, v___y_1892_);
lean_dec(v___y_1892_);
lean_dec_ref(v___y_1891_);
lean_dec(v___y_1890_);
lean_dec_ref(v___y_1889_);
lean_dec(v___y_1888_);
lean_dec_ref(v___y_1887_);
lean_dec(v___y_1886_);
lean_dec_ref(v___y_1885_);
lean_dec(v___y_1884_);
lean_dec(v___y_1883_);
lean_dec_ref(v___y_1882_);
lean_dec_ref(v_x_1881_);
return v_res_1894_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0(lean_object* v_e_1895_){
_start:
{
if (lean_obj_tag(v_e_1895_) == 0)
{
uint8_t v___x_1896_; 
v___x_1896_ = 2;
return v___x_1896_;
}
else
{
lean_object* v_a_1897_; uint8_t v___x_1898_; 
v_a_1897_ = lean_ctor_get(v_e_1895_, 0);
v___x_1898_ = lean_unbox(v_a_1897_);
if (v___x_1898_ == 0)
{
uint8_t v___x_1899_; 
v___x_1899_ = 1;
return v___x_1899_;
}
else
{
uint8_t v___x_1900_; 
v___x_1900_ = 0;
return v___x_1900_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0___boxed(lean_object* v_e_1901_){
_start:
{
uint8_t v_res_1902_; lean_object* v_r_1903_; 
v_res_1902_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0(v_e_1901_);
lean_dec_ref(v_e_1901_);
v_r_1903_ = lean_box(v_res_1902_);
return v_r_1903_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(lean_object* v_cls_1904_, uint8_t v_collapsed_1905_, lean_object* v_tag_1906_, lean_object* v_opts_1907_, uint8_t v_clsEnabled_1908_, lean_object* v_oldTraces_1909_, lean_object* v_msg_1910_, lean_object* v_resStartStop_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_){
_start:
{
lean_object* v_fst_1924_; lean_object* v_snd_1925_; lean_object* v___y_1927_; lean_object* v___y_1928_; lean_object* v_data_1929_; lean_object* v_fst_1940_; lean_object* v_snd_1941_; lean_object* v___x_1942_; uint8_t v___x_1943_; lean_object* v___y_1945_; lean_object* v_a_1946_; uint8_t v___y_1961_; double v___y_1993_; 
v_fst_1924_ = lean_ctor_get(v_resStartStop_1911_, 0);
lean_inc(v_fst_1924_);
v_snd_1925_ = lean_ctor_get(v_resStartStop_1911_, 1);
lean_inc(v_snd_1925_);
lean_dec_ref(v_resStartStop_1911_);
v_fst_1940_ = lean_ctor_get(v_snd_1925_, 0);
lean_inc(v_fst_1940_);
v_snd_1941_ = lean_ctor_get(v_snd_1925_, 1);
lean_inc(v_snd_1941_);
lean_dec(v_snd_1925_);
v___x_1942_ = l_Lean_trace_profiler;
v___x_1943_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1907_, v___x_1942_);
if (v___x_1943_ == 0)
{
v___y_1961_ = v___x_1943_;
goto v___jp_1960_;
}
else
{
lean_object* v___x_1998_; uint8_t v___x_1999_; 
v___x_1998_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1999_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1907_, v___x_1998_);
if (v___x_1999_ == 0)
{
lean_object* v___x_2000_; lean_object* v___x_2001_; double v___x_2002_; double v___x_2003_; double v___x_2004_; 
v___x_2000_ = l_Lean_trace_profiler_threshold;
v___x_2001_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1907_, v___x_2000_);
v___x_2002_ = lean_float_of_nat(v___x_2001_);
lean_dec(v___x_2001_);
v___x_2003_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__2, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__2_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__2);
v___x_2004_ = lean_float_div(v___x_2002_, v___x_2003_);
v___y_1993_ = v___x_2004_;
goto v___jp_1992_;
}
else
{
lean_object* v___x_2005_; lean_object* v___x_2006_; double v___x_2007_; 
v___x_2005_ = l_Lean_trace_profiler_threshold;
v___x_2006_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1907_, v___x_2005_);
v___x_2007_ = lean_float_of_nat(v___x_2006_);
lean_dec(v___x_2006_);
v___y_1993_ = v___x_2007_;
goto v___jp_1992_;
}
}
v___jp_1926_:
{
lean_object* v___x_1930_; 
lean_inc(v___y_1927_);
v___x_1930_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(v_oldTraces_1909_, v_data_1929_, v___y_1927_, v___y_1928_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_);
if (lean_obj_tag(v___x_1930_) == 0)
{
lean_object* v___x_1931_; 
lean_dec_ref_known(v___x_1930_, 1);
v___x_1931_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_fst_1924_);
return v___x_1931_;
}
else
{
lean_object* v_a_1932_; lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_1939_; 
lean_dec(v_fst_1924_);
v_a_1932_ = lean_ctor_get(v___x_1930_, 0);
v_isSharedCheck_1939_ = !lean_is_exclusive(v___x_1930_);
if (v_isSharedCheck_1939_ == 0)
{
v___x_1934_ = v___x_1930_;
v_isShared_1935_ = v_isSharedCheck_1939_;
goto v_resetjp_1933_;
}
else
{
lean_inc(v_a_1932_);
lean_dec(v___x_1930_);
v___x_1934_ = lean_box(0);
v_isShared_1935_ = v_isSharedCheck_1939_;
goto v_resetjp_1933_;
}
v_resetjp_1933_:
{
lean_object* v___x_1937_; 
if (v_isShared_1935_ == 0)
{
v___x_1937_ = v___x_1934_;
goto v_reusejp_1936_;
}
else
{
lean_object* v_reuseFailAlloc_1938_; 
v_reuseFailAlloc_1938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1938_, 0, v_a_1932_);
v___x_1937_ = v_reuseFailAlloc_1938_;
goto v_reusejp_1936_;
}
v_reusejp_1936_:
{
return v___x_1937_;
}
}
}
}
v___jp_1944_:
{
uint8_t v_result_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; double v___x_1950_; lean_object* v_data_1951_; 
v_result_1947_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0(v_fst_1924_);
v___x_1948_ = lean_box(v_result_1947_);
v___x_1949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1949_, 0, v___x_1948_);
v___x_1950_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0);
lean_inc_ref(v_tag_1906_);
lean_inc_ref(v___x_1949_);
lean_inc(v_cls_1904_);
v_data_1951_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1951_, 0, v_cls_1904_);
lean_ctor_set(v_data_1951_, 1, v___x_1949_);
lean_ctor_set(v_data_1951_, 2, v_tag_1906_);
lean_ctor_set_float(v_data_1951_, sizeof(void*)*3, v___x_1950_);
lean_ctor_set_float(v_data_1951_, sizeof(void*)*3 + 8, v___x_1950_);
lean_ctor_set_uint8(v_data_1951_, sizeof(void*)*3 + 16, v_collapsed_1905_);
if (v___x_1943_ == 0)
{
lean_dec_ref_known(v___x_1949_, 1);
lean_dec(v_snd_1941_);
lean_dec(v_fst_1940_);
lean_dec_ref(v_tag_1906_);
lean_dec(v_cls_1904_);
v___y_1927_ = v___y_1945_;
v___y_1928_ = v_a_1946_;
v_data_1929_ = v_data_1951_;
goto v___jp_1926_;
}
else
{
lean_object* v_data_1952_; double v___x_1953_; double v___x_1954_; 
lean_dec_ref_known(v_data_1951_, 3);
v_data_1952_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1952_, 0, v_cls_1904_);
lean_ctor_set(v_data_1952_, 1, v___x_1949_);
lean_ctor_set(v_data_1952_, 2, v_tag_1906_);
v___x_1953_ = lean_unbox_float(v_fst_1940_);
lean_dec(v_fst_1940_);
lean_ctor_set_float(v_data_1952_, sizeof(void*)*3, v___x_1953_);
v___x_1954_ = lean_unbox_float(v_snd_1941_);
lean_dec(v_snd_1941_);
lean_ctor_set_float(v_data_1952_, sizeof(void*)*3 + 8, v___x_1954_);
lean_ctor_set_uint8(v_data_1952_, sizeof(void*)*3 + 16, v_collapsed_1905_);
v___y_1927_ = v___y_1945_;
v___y_1928_ = v_a_1946_;
v_data_1929_ = v_data_1952_;
goto v___jp_1926_;
}
}
v___jp_1955_:
{
lean_object* v_ref_1956_; lean_object* v___x_1957_; 
v_ref_1956_ = lean_ctor_get(v___y_1921_, 2);
lean_inc(v___y_1922_);
lean_inc_ref(v___y_1921_);
lean_inc(v___y_1920_);
lean_inc_ref(v___y_1919_);
lean_inc(v___y_1918_);
lean_inc_ref(v___y_1917_);
lean_inc(v___y_1916_);
lean_inc_ref(v___y_1915_);
lean_inc(v___y_1914_);
lean_inc(v___y_1913_);
lean_inc_ref(v___y_1912_);
lean_inc(v_fst_1924_);
v___x_1957_ = lean_apply_13(v_msg_1910_, v_fst_1924_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_, lean_box(0));
if (lean_obj_tag(v___x_1957_) == 0)
{
lean_object* v_a_1958_; 
v_a_1958_ = lean_ctor_get(v___x_1957_, 0);
lean_inc(v_a_1958_);
lean_dec_ref_known(v___x_1957_, 1);
v___y_1945_ = v_ref_1956_;
v_a_1946_ = v_a_1958_;
goto v___jp_1944_;
}
else
{
lean_object* v___x_1959_; 
lean_dec_ref_known(v___x_1957_, 1);
v___x_1959_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1);
v___y_1945_ = v_ref_1956_;
v_a_1946_ = v___x_1959_;
goto v___jp_1944_;
}
}
v___jp_1960_:
{
if (v_clsEnabled_1908_ == 0)
{
if (v___y_1961_ == 0)
{
lean_object* v___x_1962_; lean_object* v_traceState_1963_; lean_object* v_env_1964_; lean_object* v_nextMacroScope_1965_; lean_object* v_ngen_1966_; lean_object* v_auxDeclNGen_1967_; lean_object* v_cache_1968_; lean_object* v_recordedDeps_1969_; lean_object* v_messages_1970_; lean_object* v_infoState_1971_; lean_object* v_snapshotTasks_1972_; lean_object* v___x_1974_; uint8_t v_isShared_1975_; uint8_t v_isSharedCheck_1991_; 
lean_dec(v_snd_1941_);
lean_dec(v_fst_1940_);
lean_dec_ref(v_msg_1910_);
lean_dec_ref(v_tag_1906_);
lean_dec(v_cls_1904_);
v___x_1962_ = lean_st_ref_take(v___y_1922_);
v_traceState_1963_ = lean_ctor_get(v___x_1962_, 4);
v_env_1964_ = lean_ctor_get(v___x_1962_, 0);
v_nextMacroScope_1965_ = lean_ctor_get(v___x_1962_, 1);
v_ngen_1966_ = lean_ctor_get(v___x_1962_, 2);
v_auxDeclNGen_1967_ = lean_ctor_get(v___x_1962_, 3);
v_cache_1968_ = lean_ctor_get(v___x_1962_, 5);
v_recordedDeps_1969_ = lean_ctor_get(v___x_1962_, 6);
v_messages_1970_ = lean_ctor_get(v___x_1962_, 7);
v_infoState_1971_ = lean_ctor_get(v___x_1962_, 8);
v_snapshotTasks_1972_ = lean_ctor_get(v___x_1962_, 9);
v_isSharedCheck_1991_ = !lean_is_exclusive(v___x_1962_);
if (v_isSharedCheck_1991_ == 0)
{
v___x_1974_ = v___x_1962_;
v_isShared_1975_ = v_isSharedCheck_1991_;
goto v_resetjp_1973_;
}
else
{
lean_inc(v_snapshotTasks_1972_);
lean_inc(v_infoState_1971_);
lean_inc(v_messages_1970_);
lean_inc(v_recordedDeps_1969_);
lean_inc(v_cache_1968_);
lean_inc(v_traceState_1963_);
lean_inc(v_auxDeclNGen_1967_);
lean_inc(v_ngen_1966_);
lean_inc(v_nextMacroScope_1965_);
lean_inc(v_env_1964_);
lean_dec(v___x_1962_);
v___x_1974_ = lean_box(0);
v_isShared_1975_ = v_isSharedCheck_1991_;
goto v_resetjp_1973_;
}
v_resetjp_1973_:
{
uint64_t v_tid_1976_; lean_object* v_traces_1977_; lean_object* v___x_1979_; uint8_t v_isShared_1980_; uint8_t v_isSharedCheck_1990_; 
v_tid_1976_ = lean_ctor_get_uint64(v_traceState_1963_, sizeof(void*)*1);
v_traces_1977_ = lean_ctor_get(v_traceState_1963_, 0);
v_isSharedCheck_1990_ = !lean_is_exclusive(v_traceState_1963_);
if (v_isSharedCheck_1990_ == 0)
{
v___x_1979_ = v_traceState_1963_;
v_isShared_1980_ = v_isSharedCheck_1990_;
goto v_resetjp_1978_;
}
else
{
lean_inc(v_traces_1977_);
lean_dec(v_traceState_1963_);
v___x_1979_ = lean_box(0);
v_isShared_1980_ = v_isSharedCheck_1990_;
goto v_resetjp_1978_;
}
v_resetjp_1978_:
{
lean_object* v___x_1981_; lean_object* v___x_1983_; 
v___x_1981_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1909_, v_traces_1977_);
lean_dec_ref(v_traces_1977_);
if (v_isShared_1980_ == 0)
{
lean_ctor_set(v___x_1979_, 0, v___x_1981_);
v___x_1983_ = v___x_1979_;
goto v_reusejp_1982_;
}
else
{
lean_object* v_reuseFailAlloc_1989_; 
v_reuseFailAlloc_1989_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1989_, 0, v___x_1981_);
lean_ctor_set_uint64(v_reuseFailAlloc_1989_, sizeof(void*)*1, v_tid_1976_);
v___x_1983_ = v_reuseFailAlloc_1989_;
goto v_reusejp_1982_;
}
v_reusejp_1982_:
{
lean_object* v___x_1985_; 
if (v_isShared_1975_ == 0)
{
lean_ctor_set(v___x_1974_, 4, v___x_1983_);
v___x_1985_ = v___x_1974_;
goto v_reusejp_1984_;
}
else
{
lean_object* v_reuseFailAlloc_1988_; 
v_reuseFailAlloc_1988_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1988_, 0, v_env_1964_);
lean_ctor_set(v_reuseFailAlloc_1988_, 1, v_nextMacroScope_1965_);
lean_ctor_set(v_reuseFailAlloc_1988_, 2, v_ngen_1966_);
lean_ctor_set(v_reuseFailAlloc_1988_, 3, v_auxDeclNGen_1967_);
lean_ctor_set(v_reuseFailAlloc_1988_, 4, v___x_1983_);
lean_ctor_set(v_reuseFailAlloc_1988_, 5, v_cache_1968_);
lean_ctor_set(v_reuseFailAlloc_1988_, 6, v_recordedDeps_1969_);
lean_ctor_set(v_reuseFailAlloc_1988_, 7, v_messages_1970_);
lean_ctor_set(v_reuseFailAlloc_1988_, 8, v_infoState_1971_);
lean_ctor_set(v_reuseFailAlloc_1988_, 9, v_snapshotTasks_1972_);
v___x_1985_ = v_reuseFailAlloc_1988_;
goto v_reusejp_1984_;
}
v_reusejp_1984_:
{
lean_object* v___x_1986_; lean_object* v___x_1987_; 
v___x_1986_ = lean_st_ref_put(v___y_1922_, v___x_1985_);
v___x_1987_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_fst_1924_);
return v___x_1987_;
}
}
}
}
}
else
{
goto v___jp_1955_;
}
}
else
{
goto v___jp_1955_;
}
}
v___jp_1992_:
{
double v___x_1994_; double v___x_1995_; double v___x_1996_; uint8_t v___x_1997_; 
v___x_1994_ = lean_unbox_float(v_snd_1941_);
v___x_1995_ = lean_unbox_float(v_fst_1940_);
v___x_1996_ = lean_float_sub(v___x_1994_, v___x_1995_);
v___x_1997_ = lean_float_decLt(v___y_1993_, v___x_1996_);
v___y_1961_ = v___x_1997_;
goto v___jp_1960_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0___boxed(lean_object** _args){
lean_object* v_cls_2008_ = _args[0];
lean_object* v_collapsed_2009_ = _args[1];
lean_object* v_tag_2010_ = _args[2];
lean_object* v_opts_2011_ = _args[3];
lean_object* v_clsEnabled_2012_ = _args[4];
lean_object* v_oldTraces_2013_ = _args[5];
lean_object* v_msg_2014_ = _args[6];
lean_object* v_resStartStop_2015_ = _args[7];
lean_object* v___y_2016_ = _args[8];
lean_object* v___y_2017_ = _args[9];
lean_object* v___y_2018_ = _args[10];
lean_object* v___y_2019_ = _args[11];
lean_object* v___y_2020_ = _args[12];
lean_object* v___y_2021_ = _args[13];
lean_object* v___y_2022_ = _args[14];
lean_object* v___y_2023_ = _args[15];
lean_object* v___y_2024_ = _args[16];
lean_object* v___y_2025_ = _args[17];
lean_object* v___y_2026_ = _args[18];
lean_object* v___y_2027_ = _args[19];
_start:
{
uint8_t v_collapsed_boxed_2028_; uint8_t v_clsEnabled_boxed_2029_; lean_object* v_res_2030_; 
v_collapsed_boxed_2028_ = lean_unbox(v_collapsed_2009_);
v_clsEnabled_boxed_2029_ = lean_unbox(v_clsEnabled_2012_);
v_res_2030_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v_cls_2008_, v_collapsed_boxed_2028_, v_tag_2010_, v_opts_2011_, v_clsEnabled_boxed_2029_, v_oldTraces_2013_, v_msg_2014_, v_resStartStop_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_, v___y_2025_, v___y_2026_);
lean_dec(v___y_2026_);
lean_dec_ref(v___y_2025_);
lean_dec(v___y_2024_);
lean_dec_ref(v___y_2023_);
lean_dec(v___y_2022_);
lean_dec_ref(v___y_2021_);
lean_dec(v___y_2020_);
lean_dec_ref(v___y_2019_);
lean_dec(v___y_2018_);
lean_dec(v___y_2017_);
lean_dec_ref(v___y_2016_);
lean_dec_ref(v_opts_2011_);
return v_res_2030_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1(void){
_start:
{
lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; 
v___x_2035_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2036_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__10));
v___x_2037_ = l_Lean_Name_append(v___x_2036_, v___x_2035_);
return v___x_2037_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3(void){
_start:
{
lean_object* v___x_2039_; lean_object* v___x_2040_; 
v___x_2039_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__2));
v___x_2040_ = l_Lean_stringToMessageData(v___x_2039_);
return v___x_2040_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline(lean_object* v_a_2041_, lean_object* v_a_2042_, lean_object* v_a_2043_, lean_object* v_a_2044_, lean_object* v_a_2045_, lean_object* v_a_2046_, lean_object* v_a_2047_, lean_object* v_a_2048_, lean_object* v_a_2049_, lean_object* v_a_2050_, lean_object* v_a_2051_){
_start:
{
uint8_t v___y_2054_; uint8_t v___y_2055_; lean_object* v___y_2056_; lean_object* v___y_2072_; lean_object* v___y_2073_; lean_object* v___y_2074_; lean_object* v___y_2075_; lean_object* v___y_2076_; lean_object* v___y_2077_; lean_object* v___y_2078_; lean_object* v___y_2079_; lean_object* v___y_2080_; uint8_t v___y_2081_; lean_object* v___y_2082_; lean_object* v___y_2083_; uint8_t v___y_2084_; lean_object* v___y_2085_; lean_object* v___y_2086_; uint8_t v___y_2087_; lean_object* v___y_2088_; lean_object* v___y_2089_; lean_object* v___y_2090_; uint8_t v___y_2091_; lean_object* v___y_2092_; lean_object* v_a_2093_; lean_object* v___y_2103_; lean_object* v___y_2104_; lean_object* v___y_2105_; lean_object* v___y_2106_; lean_object* v___y_2107_; lean_object* v___y_2108_; lean_object* v___y_2109_; lean_object* v___y_2110_; uint8_t v___y_2111_; lean_object* v___y_2112_; lean_object* v___y_2113_; uint8_t v___y_2114_; lean_object* v___y_2115_; lean_object* v___y_2116_; uint8_t v___y_2117_; lean_object* v___y_2118_; lean_object* v___y_2119_; lean_object* v___y_2120_; lean_object* v___y_2121_; uint8_t v___y_2122_; lean_object* v___y_2123_; lean_object* v_a_2124_; lean_object* v___y_2137_; lean_object* v___y_2138_; lean_object* v___y_2139_; lean_object* v___y_2140_; lean_object* v___y_2141_; lean_object* v___y_2142_; lean_object* v___y_2143_; lean_object* v___y_2144_; lean_object* v___y_2145_; uint8_t v___y_2146_; lean_object* v___y_2147_; uint8_t v___y_2148_; lean_object* v___y_2149_; lean_object* v___y_2150_; uint8_t v___y_2151_; lean_object* v___y_2152_; lean_object* v___y_2153_; lean_object* v___y_2154_; lean_object* v___y_2155_; uint8_t v___y_2156_; lean_object* v___y_2198_; uint8_t v___y_2199_; lean_object* v___y_2200_; lean_object* v___y_2201_; lean_object* v___y_2202_; lean_object* v___y_2203_; lean_object* v___y_2204_; lean_object* v___y_2205_; lean_object* v___y_2206_; lean_object* v___y_2207_; lean_object* v___y_2208_; lean_object* v___y_2209_; lean_object* v___y_2210_; lean_object* v___y_2248_; lean_object* v___y_2249_; lean_object* v___y_2250_; lean_object* v___y_2251_; lean_object* v___y_2252_; lean_object* v___y_2253_; lean_object* v___y_2254_; lean_object* v___y_2255_; lean_object* v___y_2256_; lean_object* v___y_2257_; lean_object* v___y_2258_; uint8_t v___y_2259_; lean_object* v___y_2260_; lean_object* v___y_2261_; lean_object* v___y_2273_; lean_object* v___y_2274_; lean_object* v___y_2275_; lean_object* v___y_2276_; lean_object* v___y_2277_; lean_object* v___y_2278_; lean_object* v___y_2279_; lean_object* v___y_2280_; lean_object* v___y_2281_; lean_object* v___y_2282_; uint8_t v___y_2283_; uint8_t v___y_2284_; lean_object* v___y_2285_; lean_object* v___y_2286_; lean_object* v___y_2287_; lean_object* v___y_2288_; lean_object* v___y_2289_; lean_object* v___y_2290_; lean_object* v___y_2291_; uint8_t v___y_2292_; lean_object* v___y_2293_; lean_object* v_a_2294_; lean_object* v___y_2304_; lean_object* v___y_2305_; lean_object* v___y_2306_; lean_object* v___y_2307_; lean_object* v___y_2308_; lean_object* v___y_2309_; lean_object* v___y_2310_; lean_object* v___y_2311_; lean_object* v___y_2312_; lean_object* v___y_2313_; uint8_t v___y_2314_; uint8_t v___y_2315_; lean_object* v___y_2316_; lean_object* v___y_2317_; lean_object* v___y_2318_; lean_object* v___y_2319_; lean_object* v___y_2320_; lean_object* v___y_2321_; lean_object* v___y_2322_; uint8_t v___y_2323_; lean_object* v___y_2324_; lean_object* v_a_2325_; lean_object* v___y_2338_; lean_object* v___y_2339_; lean_object* v___y_2340_; lean_object* v___y_2341_; lean_object* v___y_2342_; lean_object* v___y_2343_; lean_object* v___y_2344_; lean_object* v___y_2345_; lean_object* v___y_2346_; uint8_t v___y_2347_; uint8_t v___y_2348_; lean_object* v___y_2349_; lean_object* v___y_2350_; lean_object* v___y_2351_; lean_object* v___y_2352_; lean_object* v___y_2353_; lean_object* v___y_2354_; lean_object* v___y_2355_; uint8_t v___y_2356_; lean_object* v___y_2357_; lean_object* v___y_2399_; uint8_t v_fixedInt_2400_; uint8_t v___y_2401_; lean_object* v___y_2402_; lean_object* v___y_2403_; lean_object* v___y_2404_; lean_object* v___y_2405_; lean_object* v___y_2406_; lean_object* v___y_2407_; lean_object* v___y_2408_; lean_object* v___y_2409_; lean_object* v___y_2410_; lean_object* v___y_2411_; lean_object* v___y_2412_; lean_object* v___y_2431_; lean_object* v___y_2432_; lean_object* v___y_2433_; lean_object* v___y_2434_; lean_object* v___y_2435_; lean_object* v___y_2436_; lean_object* v___y_2437_; lean_object* v___y_2438_; lean_object* v___y_2439_; lean_object* v___y_2440_; uint8_t v___y_2441_; lean_object* v___y_2442_; lean_object* v___y_2443_; lean_object* v___y_2444_; lean_object* v___y_2457_; lean_object* v___y_2458_; lean_object* v___y_2459_; lean_object* v___y_2460_; uint8_t v___y_2461_; lean_object* v___y_2462_; lean_object* v___y_2463_; lean_object* v___y_2464_; lean_object* v___y_2465_; lean_object* v___y_2466_; uint8_t v___y_2467_; lean_object* v___y_2468_; lean_object* v___y_2469_; lean_object* v___y_2470_; lean_object* v___y_2471_; lean_object* v___y_2472_; lean_object* v___y_2473_; uint8_t v___y_2474_; lean_object* v___y_2475_; lean_object* v___y_2476_; lean_object* v___y_2477_; lean_object* v_a_2478_; lean_object* v___y_2488_; lean_object* v___y_2489_; lean_object* v___y_2490_; uint8_t v___y_2491_; lean_object* v___y_2492_; lean_object* v___y_2493_; lean_object* v___y_2494_; lean_object* v___y_2495_; lean_object* v___y_2496_; lean_object* v___y_2497_; uint8_t v___y_2498_; lean_object* v___y_2499_; lean_object* v___y_2500_; lean_object* v___y_2501_; lean_object* v___y_2502_; lean_object* v___y_2503_; lean_object* v___y_2504_; uint8_t v___y_2505_; lean_object* v___y_2506_; lean_object* v___y_2507_; lean_object* v___y_2508_; lean_object* v_a_2509_; lean_object* v___y_2522_; lean_object* v___y_2523_; lean_object* v___y_2524_; lean_object* v___y_2525_; uint8_t v___y_2526_; lean_object* v___y_2527_; lean_object* v___y_2528_; lean_object* v___y_2529_; lean_object* v___y_2530_; lean_object* v___y_2531_; uint8_t v___y_2532_; lean_object* v___y_2533_; lean_object* v___y_2534_; lean_object* v___y_2535_; lean_object* v___y_2536_; lean_object* v___y_2537_; lean_object* v___y_2538_; uint8_t v___y_2539_; lean_object* v___y_2540_; lean_object* v___y_2541_; lean_object* v___y_2583_; uint8_t v_fixedInt_2584_; uint8_t v_enums_2585_; uint8_t v___y_2586_; lean_object* v___y_2587_; lean_object* v___y_2588_; lean_object* v___y_2589_; lean_object* v___y_2590_; lean_object* v___y_2591_; lean_object* v___y_2592_; lean_object* v___y_2593_; lean_object* v___y_2594_; lean_object* v___y_2595_; lean_object* v___y_2596_; lean_object* v___y_2597_; lean_object* v___y_2616_; lean_object* v___y_2617_; lean_object* v___y_2618_; lean_object* v___y_2619_; lean_object* v___y_2620_; lean_object* v___y_2621_; lean_object* v___y_2622_; lean_object* v___y_2623_; lean_object* v___y_2624_; lean_object* v___y_2625_; lean_object* v___y_2626_; lean_object* v___y_2627_; uint8_t v___y_2628_; lean_object* v___y_2629_; lean_object* v___y_2643_; lean_object* v___y_2644_; lean_object* v___y_2645_; lean_object* v___y_2646_; uint8_t v___y_2647_; lean_object* v___y_2648_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v___y_2651_; lean_object* v___y_2652_; uint8_t v___y_2653_; lean_object* v___y_2654_; lean_object* v___y_2655_; lean_object* v___y_2656_; lean_object* v___y_2657_; lean_object* v___y_2658_; lean_object* v___y_2659_; lean_object* v___y_2660_; lean_object* v___y_2661_; lean_object* v___y_2662_; uint8_t v___y_2663_; lean_object* v_a_2664_; lean_object* v___y_2674_; lean_object* v___y_2675_; lean_object* v___y_2676_; lean_object* v___y_2677_; uint8_t v___y_2678_; lean_object* v___y_2679_; lean_object* v___y_2680_; lean_object* v___y_2681_; lean_object* v___y_2682_; lean_object* v___y_2683_; uint8_t v___y_2684_; lean_object* v___y_2685_; lean_object* v___y_2686_; lean_object* v___y_2687_; lean_object* v___y_2688_; lean_object* v___y_2689_; lean_object* v___y_2690_; lean_object* v___y_2691_; lean_object* v___y_2692_; lean_object* v___y_2693_; uint8_t v___y_2694_; lean_object* v_a_2695_; lean_object* v___y_2708_; lean_object* v___y_2709_; lean_object* v___y_2710_; lean_object* v___y_2711_; lean_object* v___y_2712_; uint8_t v___y_2713_; lean_object* v___y_2714_; lean_object* v___y_2715_; lean_object* v___y_2716_; lean_object* v___y_2717_; uint8_t v___y_2718_; lean_object* v___y_2719_; lean_object* v___y_2720_; lean_object* v___y_2721_; lean_object* v___y_2722_; lean_object* v___y_2723_; lean_object* v___y_2724_; lean_object* v___y_2725_; lean_object* v___y_2726_; uint8_t v___y_2727_; lean_object* v___y_2769_; uint8_t v_structures_2770_; uint8_t v_fixedInt_2771_; uint8_t v_enums_2772_; uint8_t v___y_2773_; lean_object* v___y_2774_; lean_object* v___y_2775_; lean_object* v___y_2776_; lean_object* v___y_2777_; lean_object* v___y_2778_; lean_object* v___y_2779_; lean_object* v___y_2780_; lean_object* v___y_2781_; lean_object* v___y_2782_; lean_object* v___y_2783_; lean_object* v___y_2784_; lean_object* v___y_2803_; lean_object* v___y_2804_; lean_object* v___y_2805_; lean_object* v___y_2806_; lean_object* v___y_2807_; lean_object* v___y_2808_; lean_object* v___y_2809_; lean_object* v___y_2810_; lean_object* v___y_2811_; lean_object* v___y_2812_; lean_object* v___y_2813_; lean_object* v___y_2814_; uint8_t v___y_2815_; lean_object* v___y_2816_; lean_object* v___y_2831_; lean_object* v___y_2832_; lean_object* v___y_2833_; lean_object* v___y_2834_; lean_object* v___y_2835_; lean_object* v___y_2836_; lean_object* v___y_2837_; lean_object* v___y_2838_; lean_object* v___y_2839_; uint8_t v___y_2840_; lean_object* v___y_2841_; lean_object* v___y_2842_; lean_object* v___y_2843_; lean_object* v___y_2844_; lean_object* v___y_2845_; lean_object* v___y_2846_; lean_object* v___y_2847_; lean_object* v___y_2848_; uint8_t v___y_2849_; lean_object* v___y_2850_; uint8_t v___y_2851_; lean_object* v_a_2852_; lean_object* v___y_2865_; lean_object* v___y_2866_; lean_object* v___y_2867_; lean_object* v___y_2868_; lean_object* v___y_2869_; lean_object* v___y_2870_; lean_object* v___y_2871_; lean_object* v___y_2872_; uint8_t v___y_2873_; lean_object* v___y_2874_; lean_object* v___y_2875_; lean_object* v___y_2876_; lean_object* v___y_2877_; lean_object* v___y_2878_; lean_object* v___y_2879_; lean_object* v___y_2880_; lean_object* v___y_2881_; lean_object* v___y_2882_; uint8_t v___y_2883_; lean_object* v___y_2884_; uint8_t v___y_2885_; lean_object* v_a_2886_; lean_object* v___y_2896_; lean_object* v___y_2897_; lean_object* v___y_2898_; lean_object* v___y_2899_; lean_object* v___y_2900_; lean_object* v___y_2901_; lean_object* v___y_2902_; lean_object* v___y_2903_; uint8_t v___y_2904_; lean_object* v___y_2905_; lean_object* v___y_2906_; lean_object* v___y_2907_; lean_object* v___y_2908_; lean_object* v___y_2909_; lean_object* v___y_2910_; lean_object* v___y_2911_; lean_object* v___y_2912_; lean_object* v___y_2913_; uint8_t v___y_2914_; uint8_t v___y_2915_; lean_object* v___y_2957_; lean_object* v___y_2958_; lean_object* v___y_2959_; lean_object* v___y_2960_; lean_object* v___y_2961_; lean_object* v___y_2962_; lean_object* v___y_2963_; lean_object* v___y_2964_; lean_object* v___y_2965_; lean_object* v___y_2966_; lean_object* v___y_2967_; lean_object* v___y_2968_; lean_object* v___y_2969_; lean_object* v___y_3003_; lean_object* v___y_3004_; lean_object* v___y_3005_; lean_object* v___y_3006_; lean_object* v___y_3007_; lean_object* v___y_3008_; lean_object* v___y_3009_; uint8_t v___y_3010_; lean_object* v___y_3011_; lean_object* v___y_3012_; lean_object* v___y_3013_; lean_object* v___y_3014_; lean_object* v___y_3015_; lean_object* v___y_3016_; lean_object* v___y_3017_; uint8_t v___y_3018_; lean_object* v___y_3019_; lean_object* v___y_3020_; lean_object* v___y_3021_; lean_object* v___y_3022_; lean_object* v_a_3023_; lean_object* v___y_3033_; lean_object* v___y_3034_; lean_object* v___y_3035_; lean_object* v___y_3036_; lean_object* v___y_3037_; lean_object* v___y_3038_; lean_object* v___y_3039_; uint8_t v___y_3040_; lean_object* v___y_3041_; lean_object* v___y_3042_; lean_object* v___y_3043_; lean_object* v___y_3044_; lean_object* v___y_3045_; lean_object* v___y_3046_; lean_object* v___y_3047_; uint8_t v___y_3048_; lean_object* v___y_3049_; lean_object* v___y_3050_; lean_object* v___y_3051_; lean_object* v___y_3052_; lean_object* v_a_3053_; lean_object* v___y_3066_; lean_object* v___y_3067_; lean_object* v___y_3068_; lean_object* v___y_3069_; lean_object* v___y_3070_; lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v___y_3073_; uint8_t v___y_3074_; lean_object* v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3077_; lean_object* v___y_3078_; uint8_t v___y_3079_; lean_object* v___y_3080_; lean_object* v___y_3081_; lean_object* v___y_3082_; lean_object* v___y_3083_; lean_object* v___y_3084_; lean_object* v___y_3126_; lean_object* v___y_3127_; lean_object* v___y_3128_; lean_object* v___y_3129_; lean_object* v___y_3130_; lean_object* v___y_3131_; lean_object* v___y_3132_; lean_object* v___y_3133_; lean_object* v___y_3134_; lean_object* v___y_3135_; lean_object* v___y_3136_; lean_object* v___y_3137_; lean_object* v___y_3156_; lean_object* v___y_3157_; lean_object* v___y_3158_; lean_object* v___y_3159_; lean_object* v___y_3160_; lean_object* v___y_3161_; lean_object* v___y_3162_; lean_object* v___y_3163_; lean_object* v___y_3164_; lean_object* v___y_3165_; lean_object* v___y_3166_; lean_object* v___y_3167_; uint8_t v___y_3168_; lean_object* v___y_3169_; lean_object* v___y_3181_; lean_object* v___y_3182_; lean_object* v___y_3183_; lean_object* v___y_3184_; lean_object* v___y_3185_; uint8_t v___y_3186_; lean_object* v___y_3187_; lean_object* v___y_3188_; lean_object* v___y_3189_; lean_object* v___y_3190_; lean_object* v___y_3191_; uint8_t v___y_3192_; lean_object* v___y_3193_; lean_object* v___y_3194_; lean_object* v___y_3195_; lean_object* v___y_3196_; lean_object* v___y_3197_; lean_object* v___y_3198_; lean_object* v___y_3199_; lean_object* v___y_3200_; uint8_t v___y_3201_; lean_object* v_a_3202_; lean_object* v___y_3212_; lean_object* v___y_3213_; lean_object* v___y_3214_; lean_object* v___y_3215_; lean_object* v___y_3216_; uint8_t v___y_3217_; lean_object* v___y_3218_; lean_object* v___y_3219_; lean_object* v___y_3220_; lean_object* v___y_3221_; lean_object* v___y_3222_; uint8_t v___y_3223_; lean_object* v___y_3224_; lean_object* v___y_3225_; lean_object* v___y_3226_; lean_object* v___y_3227_; lean_object* v___y_3228_; lean_object* v___y_3229_; lean_object* v___y_3230_; lean_object* v___y_3231_; uint8_t v___y_3232_; lean_object* v_a_3233_; lean_object* v___y_3246_; lean_object* v___y_3247_; lean_object* v___y_3248_; lean_object* v___y_3249_; uint8_t v___y_3250_; lean_object* v___y_3251_; lean_object* v___y_3252_; lean_object* v___y_3253_; lean_object* v___y_3254_; lean_object* v___y_3255_; uint8_t v___y_3256_; lean_object* v___y_3257_; lean_object* v___y_3258_; lean_object* v___y_3259_; lean_object* v___y_3260_; lean_object* v___y_3261_; lean_object* v___y_3262_; lean_object* v___y_3263_; lean_object* v___y_3264_; uint8_t v___y_3265_; lean_object* v___y_3307_; lean_object* v___y_3308_; lean_object* v___y_3309_; lean_object* v___y_3310_; lean_object* v___y_3311_; lean_object* v___y_3312_; lean_object* v___y_3313_; lean_object* v___y_3314_; lean_object* v___y_3315_; lean_object* v___y_3316_; lean_object* v___y_3317_; lean_object* v___y_3318_; lean_object* v___y_3337_; lean_object* v___y_3338_; lean_object* v___y_3339_; lean_object* v___y_3340_; lean_object* v___y_3341_; lean_object* v___y_3342_; lean_object* v___y_3343_; lean_object* v___y_3344_; lean_object* v___y_3345_; lean_object* v___y_3346_; lean_object* v___y_3347_; lean_object* v_toCold_3351_; lean_object* v_options_3352_; uint8_t v_hasTrace_3353_; 
v_toCold_3351_ = lean_ctor_get(v_a_2050_, 0);
v_options_3352_ = lean_ctor_get(v_toCold_3351_, 2);
v_hasTrace_3353_ = lean_ctor_get_uint8(v_options_3352_, sizeof(void*)*1);
if (v_hasTrace_3353_ == 0)
{
v___y_3337_ = v_a_2041_;
v___y_3338_ = v_a_2042_;
v___y_3339_ = v_a_2043_;
v___y_3340_ = v_a_2044_;
v___y_3341_ = v_a_2045_;
v___y_3342_ = v_a_2046_;
v___y_3343_ = v_a_2047_;
v___y_3344_ = v_a_2048_;
v___y_3345_ = v_a_2049_;
v___y_3346_ = v_a_2050_;
v___y_3347_ = v_a_2051_;
goto v___jp_3336_;
}
else
{
lean_object* v_inheritedTraceOptions_3354_; lean_object* v_cls_3355_; lean_object* v___x_3356_; uint8_t v___x_3357_; 
v_inheritedTraceOptions_3354_ = lean_ctor_get(v_toCold_3351_, 11);
v_cls_3355_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_3356_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_3357_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3354_, v_options_3352_, v___x_3356_);
if (v___x_3357_ == 0)
{
v___y_3337_ = v_a_2041_;
v___y_3338_ = v_a_2042_;
v___y_3339_ = v_a_2043_;
v___y_3340_ = v_a_2044_;
v___y_3341_ = v_a_2045_;
v___y_3342_ = v_a_2046_;
v___y_3343_ = v_a_2047_;
v___y_3344_ = v_a_2048_;
v___y_3345_ = v_a_2049_;
v___y_3346_ = v_a_2050_;
v___y_3347_ = v_a_2051_;
goto v___jp_3336_;
}
else
{
lean_object* v___x_3358_; lean_object* v___x_3359_; 
v___x_3358_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3);
v___x_3359_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(v_cls_3355_, v___x_3358_, v_a_2048_, v_a_2049_, v_a_2050_, v_a_2051_);
if (lean_obj_tag(v___x_3359_) == 0)
{
lean_dec_ref_known(v___x_3359_, 1);
v___y_3337_ = v_a_2041_;
v___y_3338_ = v_a_2042_;
v___y_3339_ = v_a_2043_;
v___y_3340_ = v_a_2044_;
v___y_3341_ = v_a_2045_;
v___y_3342_ = v_a_2046_;
v___y_3343_ = v_a_2047_;
v___y_3344_ = v_a_2048_;
v___y_3345_ = v_a_2049_;
v___y_3346_ = v_a_2050_;
v___y_3347_ = v_a_2051_;
goto v___jp_3336_;
}
else
{
lean_object* v_a_3360_; lean_object* v___x_3362_; uint8_t v_isShared_3363_; uint8_t v_isSharedCheck_3367_; 
v_a_3360_ = lean_ctor_get(v___x_3359_, 0);
v_isSharedCheck_3367_ = !lean_is_exclusive(v___x_3359_);
if (v_isSharedCheck_3367_ == 0)
{
v___x_3362_ = v___x_3359_;
v_isShared_3363_ = v_isSharedCheck_3367_;
goto v_resetjp_3361_;
}
else
{
lean_inc(v_a_3360_);
lean_dec(v___x_3359_);
v___x_3362_ = lean_box(0);
v_isShared_3363_ = v_isSharedCheck_3367_;
goto v_resetjp_3361_;
}
v_resetjp_3361_:
{
lean_object* v___x_3365_; 
if (v_isShared_3363_ == 0)
{
v___x_3365_ = v___x_3362_;
goto v_reusejp_3364_;
}
else
{
lean_object* v_reuseFailAlloc_3366_; 
v_reuseFailAlloc_3366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3366_, 0, v_a_3360_);
v___x_3365_ = v_reuseFailAlloc_3366_;
goto v_reusejp_3364_;
}
v_reusejp_3364_:
{
return v___x_3365_;
}
}
}
}
}
v___jp_2053_:
{
if (lean_obj_tag(v___y_2056_) == 0)
{
lean_object* v_a_2057_; lean_object* v___x_2059_; uint8_t v_isShared_2060_; uint8_t v_isSharedCheck_2070_; 
v_a_2057_ = lean_ctor_get(v___y_2056_, 0);
v_isSharedCheck_2070_ = !lean_is_exclusive(v___y_2056_);
if (v_isSharedCheck_2070_ == 0)
{
v___x_2059_ = v___y_2056_;
v_isShared_2060_ = v_isSharedCheck_2070_;
goto v_resetjp_2058_;
}
else
{
lean_inc(v_a_2057_);
lean_dec(v___y_2056_);
v___x_2059_ = lean_box(0);
v_isShared_2060_ = v_isSharedCheck_2070_;
goto v_resetjp_2058_;
}
v_resetjp_2058_:
{
uint8_t v___x_2061_; 
v___x_2061_ = lean_unbox(v_a_2057_);
lean_dec(v_a_2057_);
if (v___x_2061_ == 0)
{
lean_object* v___x_2062_; lean_object* v___x_2064_; 
v___x_2062_ = lean_box(v___y_2054_);
if (v_isShared_2060_ == 0)
{
lean_ctor_set(v___x_2059_, 0, v___x_2062_);
v___x_2064_ = v___x_2059_;
goto v_reusejp_2063_;
}
else
{
lean_object* v_reuseFailAlloc_2065_; 
v_reuseFailAlloc_2065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2065_, 0, v___x_2062_);
v___x_2064_ = v_reuseFailAlloc_2065_;
goto v_reusejp_2063_;
}
v_reusejp_2063_:
{
return v___x_2064_;
}
}
else
{
lean_object* v___x_2066_; lean_object* v___x_2068_; 
v___x_2066_ = lean_box(v___y_2055_);
if (v_isShared_2060_ == 0)
{
lean_ctor_set(v___x_2059_, 0, v___x_2066_);
v___x_2068_ = v___x_2059_;
goto v_reusejp_2067_;
}
else
{
lean_object* v_reuseFailAlloc_2069_; 
v_reuseFailAlloc_2069_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2069_, 0, v___x_2066_);
v___x_2068_ = v_reuseFailAlloc_2069_;
goto v_reusejp_2067_;
}
v_reusejp_2067_:
{
return v___x_2068_;
}
}
}
}
else
{
return v___y_2056_;
}
}
v___jp_2071_:
{
lean_object* v___x_2094_; double v___x_2095_; double v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; 
v___x_2094_ = lean_io_get_num_heartbeats();
v___x_2095_ = lean_float_of_nat(v___y_2072_);
lean_dec(v___y_2072_);
v___x_2096_ = lean_float_of_nat(v___x_2094_);
lean_dec(v___x_2094_);
v___x_2097_ = lean_box_float(v___x_2095_);
v___x_2098_ = lean_box_float(v___x_2096_);
v___x_2099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2099_, 0, v___x_2097_);
lean_ctor_set(v___x_2099_, 1, v___x_2098_);
v___x_2100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2100_, 0, v_a_2093_);
lean_ctor_set(v___x_2100_, 1, v___x_2099_);
lean_inc_ref(v___y_2077_);
lean_inc(v___y_2090_);
v___x_2101_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2090_, v___y_2084_, v___y_2077_, v___y_2085_, v___y_2081_, v___y_2082_, v___y_2074_, v___x_2100_, v___y_2079_, v___y_2075_, v___y_2092_, v___y_2078_, v___y_2073_, v___y_2083_, v___y_2080_, v___y_2076_, v___y_2086_, v___y_2089_, v___y_2088_);
v___y_2054_ = v___y_2087_;
v___y_2055_ = v___y_2091_;
v___y_2056_ = v___x_2101_;
goto v___jp_2053_;
}
v___jp_2102_:
{
lean_object* v___x_2125_; double v___x_2126_; double v___x_2127_; double v___x_2128_; double v___x_2129_; double v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; 
v___x_2125_ = lean_io_mono_nanos_now();
v___x_2126_ = lean_float_of_nat(v___y_2119_);
lean_dec(v___y_2119_);
v___x_2127_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_2128_ = lean_float_div(v___x_2126_, v___x_2127_);
v___x_2129_ = lean_float_of_nat(v___x_2125_);
lean_dec(v___x_2125_);
v___x_2130_ = lean_float_div(v___x_2129_, v___x_2127_);
v___x_2131_ = lean_box_float(v___x_2128_);
v___x_2132_ = lean_box_float(v___x_2130_);
v___x_2133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2133_, 0, v___x_2131_);
lean_ctor_set(v___x_2133_, 1, v___x_2132_);
v___x_2134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2134_, 0, v_a_2124_);
lean_ctor_set(v___x_2134_, 1, v___x_2133_);
lean_inc_ref(v___y_2107_);
lean_inc(v___y_2121_);
v___x_2135_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2121_, v___y_2114_, v___y_2107_, v___y_2115_, v___y_2111_, v___y_2112_, v___y_2104_, v___x_2134_, v___y_2109_, v___y_2105_, v___y_2123_, v___y_2108_, v___y_2103_, v___y_2113_, v___y_2110_, v___y_2106_, v___y_2116_, v___y_2120_, v___y_2118_);
v___y_2054_ = v___y_2117_;
v___y_2055_ = v___y_2122_;
v___y_2056_ = v___x_2135_;
goto v___jp_2053_;
}
v___jp_2136_:
{
lean_object* v___x_2157_; lean_object* v_a_2158_; lean_object* v___x_2159_; uint8_t v___x_2160_; 
v___x_2157_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2152_);
v_a_2158_ = lean_ctor_get(v___x_2157_, 0);
lean_inc(v_a_2158_);
lean_dec_ref(v___x_2157_);
v___x_2159_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2160_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2149_, v___x_2159_);
if (v___x_2160_ == 0)
{
lean_object* v___x_2161_; lean_object* v___x_2162_; 
v___x_2161_ = lean_io_mono_nanos_now();
lean_inc(v___y_2152_);
lean_inc_ref(v___y_2154_);
lean_inc(v___y_2150_);
lean_inc_ref(v___y_2141_);
lean_inc(v___y_2145_);
lean_inc_ref(v___y_2147_);
lean_inc(v___y_2137_);
lean_inc_ref(v___y_2143_);
lean_inc(v___y_2155_);
lean_inc(v___y_2139_);
lean_inc_ref(v___y_2144_);
v___x_2162_ = lean_apply_12(v___y_2140_, v___y_2144_, v___y_2139_, v___y_2155_, v___y_2143_, v___y_2137_, v___y_2147_, v___y_2145_, v___y_2141_, v___y_2150_, v___y_2154_, v___y_2152_, lean_box(0));
if (lean_obj_tag(v___x_2162_) == 0)
{
lean_object* v_a_2163_; lean_object* v___x_2165_; uint8_t v_isShared_2166_; uint8_t v_isSharedCheck_2170_; 
v_a_2163_ = lean_ctor_get(v___x_2162_, 0);
v_isSharedCheck_2170_ = !lean_is_exclusive(v___x_2162_);
if (v_isSharedCheck_2170_ == 0)
{
v___x_2165_ = v___x_2162_;
v_isShared_2166_ = v_isSharedCheck_2170_;
goto v_resetjp_2164_;
}
else
{
lean_inc(v_a_2163_);
lean_dec(v___x_2162_);
v___x_2165_ = lean_box(0);
v_isShared_2166_ = v_isSharedCheck_2170_;
goto v_resetjp_2164_;
}
v_resetjp_2164_:
{
lean_object* v___x_2168_; 
if (v_isShared_2166_ == 0)
{
lean_ctor_set_tag(v___x_2165_, 1);
v___x_2168_ = v___x_2165_;
goto v_reusejp_2167_;
}
else
{
lean_object* v_reuseFailAlloc_2169_; 
v_reuseFailAlloc_2169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2169_, 0, v_a_2163_);
v___x_2168_ = v_reuseFailAlloc_2169_;
goto v_reusejp_2167_;
}
v_reusejp_2167_:
{
v___y_2103_ = v___y_2137_;
v___y_2104_ = v___y_2138_;
v___y_2105_ = v___y_2139_;
v___y_2106_ = v___y_2141_;
v___y_2107_ = v___y_2142_;
v___y_2108_ = v___y_2143_;
v___y_2109_ = v___y_2144_;
v___y_2110_ = v___y_2145_;
v___y_2111_ = v___y_2146_;
v___y_2112_ = v_a_2158_;
v___y_2113_ = v___y_2147_;
v___y_2114_ = v___y_2148_;
v___y_2115_ = v___y_2149_;
v___y_2116_ = v___y_2150_;
v___y_2117_ = v___y_2151_;
v___y_2118_ = v___y_2152_;
v___y_2119_ = v___x_2161_;
v___y_2120_ = v___y_2154_;
v___y_2121_ = v___y_2153_;
v___y_2122_ = v___y_2156_;
v___y_2123_ = v___y_2155_;
v_a_2124_ = v___x_2168_;
goto v___jp_2102_;
}
}
}
else
{
lean_object* v_a_2171_; lean_object* v___x_2173_; uint8_t v_isShared_2174_; uint8_t v_isSharedCheck_2178_; 
v_a_2171_ = lean_ctor_get(v___x_2162_, 0);
v_isSharedCheck_2178_ = !lean_is_exclusive(v___x_2162_);
if (v_isSharedCheck_2178_ == 0)
{
v___x_2173_ = v___x_2162_;
v_isShared_2174_ = v_isSharedCheck_2178_;
goto v_resetjp_2172_;
}
else
{
lean_inc(v_a_2171_);
lean_dec(v___x_2162_);
v___x_2173_ = lean_box(0);
v_isShared_2174_ = v_isSharedCheck_2178_;
goto v_resetjp_2172_;
}
v_resetjp_2172_:
{
lean_object* v___x_2176_; 
if (v_isShared_2174_ == 0)
{
lean_ctor_set_tag(v___x_2173_, 0);
v___x_2176_ = v___x_2173_;
goto v_reusejp_2175_;
}
else
{
lean_object* v_reuseFailAlloc_2177_; 
v_reuseFailAlloc_2177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2177_, 0, v_a_2171_);
v___x_2176_ = v_reuseFailAlloc_2177_;
goto v_reusejp_2175_;
}
v_reusejp_2175_:
{
v___y_2103_ = v___y_2137_;
v___y_2104_ = v___y_2138_;
v___y_2105_ = v___y_2139_;
v___y_2106_ = v___y_2141_;
v___y_2107_ = v___y_2142_;
v___y_2108_ = v___y_2143_;
v___y_2109_ = v___y_2144_;
v___y_2110_ = v___y_2145_;
v___y_2111_ = v___y_2146_;
v___y_2112_ = v_a_2158_;
v___y_2113_ = v___y_2147_;
v___y_2114_ = v___y_2148_;
v___y_2115_ = v___y_2149_;
v___y_2116_ = v___y_2150_;
v___y_2117_ = v___y_2151_;
v___y_2118_ = v___y_2152_;
v___y_2119_ = v___x_2161_;
v___y_2120_ = v___y_2154_;
v___y_2121_ = v___y_2153_;
v___y_2122_ = v___y_2156_;
v___y_2123_ = v___y_2155_;
v_a_2124_ = v___x_2176_;
goto v___jp_2102_;
}
}
}
}
else
{
lean_object* v___x_2179_; lean_object* v___x_2180_; 
v___x_2179_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2152_);
lean_inc_ref(v___y_2154_);
lean_inc(v___y_2150_);
lean_inc_ref(v___y_2141_);
lean_inc(v___y_2145_);
lean_inc_ref(v___y_2147_);
lean_inc(v___y_2137_);
lean_inc_ref(v___y_2143_);
lean_inc(v___y_2155_);
lean_inc(v___y_2139_);
lean_inc_ref(v___y_2144_);
v___x_2180_ = lean_apply_12(v___y_2140_, v___y_2144_, v___y_2139_, v___y_2155_, v___y_2143_, v___y_2137_, v___y_2147_, v___y_2145_, v___y_2141_, v___y_2150_, v___y_2154_, v___y_2152_, lean_box(0));
if (lean_obj_tag(v___x_2180_) == 0)
{
lean_object* v_a_2181_; lean_object* v___x_2183_; uint8_t v_isShared_2184_; uint8_t v_isSharedCheck_2188_; 
v_a_2181_ = lean_ctor_get(v___x_2180_, 0);
v_isSharedCheck_2188_ = !lean_is_exclusive(v___x_2180_);
if (v_isSharedCheck_2188_ == 0)
{
v___x_2183_ = v___x_2180_;
v_isShared_2184_ = v_isSharedCheck_2188_;
goto v_resetjp_2182_;
}
else
{
lean_inc(v_a_2181_);
lean_dec(v___x_2180_);
v___x_2183_ = lean_box(0);
v_isShared_2184_ = v_isSharedCheck_2188_;
goto v_resetjp_2182_;
}
v_resetjp_2182_:
{
lean_object* v___x_2186_; 
if (v_isShared_2184_ == 0)
{
lean_ctor_set_tag(v___x_2183_, 1);
v___x_2186_ = v___x_2183_;
goto v_reusejp_2185_;
}
else
{
lean_object* v_reuseFailAlloc_2187_; 
v_reuseFailAlloc_2187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2187_, 0, v_a_2181_);
v___x_2186_ = v_reuseFailAlloc_2187_;
goto v_reusejp_2185_;
}
v_reusejp_2185_:
{
v___y_2072_ = v___x_2179_;
v___y_2073_ = v___y_2137_;
v___y_2074_ = v___y_2138_;
v___y_2075_ = v___y_2139_;
v___y_2076_ = v___y_2141_;
v___y_2077_ = v___y_2142_;
v___y_2078_ = v___y_2143_;
v___y_2079_ = v___y_2144_;
v___y_2080_ = v___y_2145_;
v___y_2081_ = v___y_2146_;
v___y_2082_ = v_a_2158_;
v___y_2083_ = v___y_2147_;
v___y_2084_ = v___y_2148_;
v___y_2085_ = v___y_2149_;
v___y_2086_ = v___y_2150_;
v___y_2087_ = v___y_2151_;
v___y_2088_ = v___y_2152_;
v___y_2089_ = v___y_2154_;
v___y_2090_ = v___y_2153_;
v___y_2091_ = v___y_2156_;
v___y_2092_ = v___y_2155_;
v_a_2093_ = v___x_2186_;
goto v___jp_2071_;
}
}
}
else
{
lean_object* v_a_2189_; lean_object* v___x_2191_; uint8_t v_isShared_2192_; uint8_t v_isSharedCheck_2196_; 
v_a_2189_ = lean_ctor_get(v___x_2180_, 0);
v_isSharedCheck_2196_ = !lean_is_exclusive(v___x_2180_);
if (v_isSharedCheck_2196_ == 0)
{
v___x_2191_ = v___x_2180_;
v_isShared_2192_ = v_isSharedCheck_2196_;
goto v_resetjp_2190_;
}
else
{
lean_inc(v_a_2189_);
lean_dec(v___x_2180_);
v___x_2191_ = lean_box(0);
v_isShared_2192_ = v_isSharedCheck_2196_;
goto v_resetjp_2190_;
}
v_resetjp_2190_:
{
lean_object* v___x_2194_; 
if (v_isShared_2192_ == 0)
{
lean_ctor_set_tag(v___x_2191_, 0);
v___x_2194_ = v___x_2191_;
goto v_reusejp_2193_;
}
else
{
lean_object* v_reuseFailAlloc_2195_; 
v_reuseFailAlloc_2195_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2195_, 0, v_a_2189_);
v___x_2194_ = v_reuseFailAlloc_2195_;
goto v_reusejp_2193_;
}
v_reusejp_2193_:
{
v___y_2072_ = v___x_2179_;
v___y_2073_ = v___y_2137_;
v___y_2074_ = v___y_2138_;
v___y_2075_ = v___y_2139_;
v___y_2076_ = v___y_2141_;
v___y_2077_ = v___y_2142_;
v___y_2078_ = v___y_2143_;
v___y_2079_ = v___y_2144_;
v___y_2080_ = v___y_2145_;
v___y_2081_ = v___y_2146_;
v___y_2082_ = v_a_2158_;
v___y_2083_ = v___y_2147_;
v___y_2084_ = v___y_2148_;
v___y_2085_ = v___y_2149_;
v___y_2086_ = v___y_2150_;
v___y_2087_ = v___y_2151_;
v___y_2088_ = v___y_2152_;
v___y_2089_ = v___y_2154_;
v___y_2090_ = v___y_2153_;
v___y_2091_ = v___y_2156_;
v___y_2092_ = v___y_2155_;
v_a_2093_ = v___x_2194_;
goto v___jp_2071_;
}
}
}
}
}
v___jp_2197_:
{
lean_object* v___x_2211_; lean_object* v_a_2212_; lean_object* v___x_2213_; 
v___x_2211_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg(v___y_2200_);
v_a_2212_ = lean_ctor_get(v___x_2211_, 0);
lean_inc(v_a_2212_);
lean_dec_ref(v___x_2211_);
v___x_2213_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline(v_a_2212_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_);
lean_dec(v_a_2212_);
if (lean_obj_tag(v___x_2213_) == 0)
{
lean_object* v_a_2214_; uint8_t v___x_2215_; 
v_a_2214_ = lean_ctor_get(v___x_2213_, 0);
v___x_2215_ = lean_unbox(v_a_2214_);
if (v___x_2215_ == 0)
{
uint8_t v_shortCircuit_2216_; 
v_shortCircuit_2216_ = lean_ctor_get_uint8(v___y_2198_, sizeof(void*)*3 + 9);
if (v_shortCircuit_2216_ == 0)
{
return v___x_2213_;
}
else
{
lean_object* v___x_2217_; lean_object* v_toCold_2218_; lean_object* v_options_2219_; uint8_t v_hasTrace_2220_; 
lean_inc(v_a_2214_);
lean_dec_ref_known(v___x_2213_, 1);
v___x_2217_ = l_Lean_Meta_Tactic_BVDecide_Normalize_shortCircuitPass;
v_toCold_2218_ = lean_ctor_get(v___y_2209_, 0);
v_options_2219_ = lean_ctor_get(v_toCold_2218_, 2);
v_hasTrace_2220_ = lean_ctor_get_uint8(v_options_2219_, sizeof(void*)*1);
if (v_hasTrace_2220_ == 0)
{
lean_object* v_run_x27_2221_; lean_object* v___x_2222_; uint8_t v___x_2223_; 
v_run_x27_2221_ = lean_ctor_get(v___x_2217_, 1);
lean_inc_ref(v_run_x27_2221_);
lean_inc(v___y_2210_);
lean_inc_ref(v___y_2209_);
lean_inc(v___y_2208_);
lean_inc_ref(v___y_2207_);
lean_inc(v___y_2206_);
lean_inc_ref(v___y_2205_);
lean_inc(v___y_2204_);
lean_inc_ref(v___y_2203_);
lean_inc(v___y_2202_);
lean_inc(v___y_2201_);
lean_inc_ref(v___y_2200_);
v___x_2222_ = lean_apply_12(v_run_x27_2221_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, lean_box(0));
v___x_2223_ = lean_unbox(v_a_2214_);
lean_dec(v_a_2214_);
v___y_2054_ = v___x_2223_;
v___y_2055_ = v___y_2199_;
v___y_2056_ = v___x_2222_;
goto v___jp_2053_;
}
else
{
lean_object* v_name_2224_; lean_object* v_run_x27_2225_; lean_object* v_inheritedTraceOptions_2226_; lean_object* v___f_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; uint8_t v___x_2231_; 
v_name_2224_ = lean_ctor_get(v___x_2217_, 0);
v_run_x27_2225_ = lean_ctor_get(v___x_2217_, 1);
v_inheritedTraceOptions_2226_ = lean_ctor_get(v_toCold_2218_, 11);
lean_inc(v_name_2224_);
v___f_2227_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2227_, 0, v_name_2224_);
v___x_2228_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2229_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_2230_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2231_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2226_, v_options_2219_, v___x_2230_);
if (v___x_2231_ == 0)
{
lean_object* v___x_2232_; uint8_t v___x_2233_; 
v___x_2232_ = l_Lean_trace_profiler;
v___x_2233_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2219_, v___x_2232_);
if (v___x_2233_ == 0)
{
lean_object* v___x_2234_; uint8_t v___x_2235_; 
lean_dec_ref(v___f_2227_);
lean_inc_ref(v_run_x27_2225_);
lean_inc(v___y_2210_);
lean_inc_ref(v___y_2209_);
lean_inc(v___y_2208_);
lean_inc_ref(v___y_2207_);
lean_inc(v___y_2206_);
lean_inc_ref(v___y_2205_);
lean_inc(v___y_2204_);
lean_inc_ref(v___y_2203_);
lean_inc(v___y_2202_);
lean_inc(v___y_2201_);
lean_inc_ref(v___y_2200_);
v___x_2234_ = lean_apply_12(v_run_x27_2225_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, lean_box(0));
v___x_2235_ = lean_unbox(v_a_2214_);
lean_dec(v_a_2214_);
v___y_2054_ = v___x_2235_;
v___y_2055_ = v___y_2199_;
v___y_2056_ = v___x_2234_;
goto v___jp_2053_;
}
else
{
uint8_t v___x_2236_; 
v___x_2236_ = lean_unbox(v_a_2214_);
lean_dec(v_a_2214_);
lean_inc_ref(v_run_x27_2225_);
v___y_2137_ = v___y_2204_;
v___y_2138_ = v___f_2227_;
v___y_2139_ = v___y_2201_;
v___y_2140_ = v_run_x27_2225_;
v___y_2141_ = v___y_2207_;
v___y_2142_ = v___x_2229_;
v___y_2143_ = v___y_2203_;
v___y_2144_ = v___y_2200_;
v___y_2145_ = v___y_2206_;
v___y_2146_ = v___x_2231_;
v___y_2147_ = v___y_2205_;
v___y_2148_ = v_hasTrace_2220_;
v___y_2149_ = v_options_2219_;
v___y_2150_ = v___y_2208_;
v___y_2151_ = v___x_2236_;
v___y_2152_ = v___y_2210_;
v___y_2153_ = v___x_2228_;
v___y_2154_ = v___y_2209_;
v___y_2155_ = v___y_2202_;
v___y_2156_ = v___y_2199_;
goto v___jp_2136_;
}
}
else
{
uint8_t v___x_2237_; 
v___x_2237_ = lean_unbox(v_a_2214_);
lean_dec(v_a_2214_);
lean_inc_ref(v_run_x27_2225_);
v___y_2137_ = v___y_2204_;
v___y_2138_ = v___f_2227_;
v___y_2139_ = v___y_2201_;
v___y_2140_ = v_run_x27_2225_;
v___y_2141_ = v___y_2207_;
v___y_2142_ = v___x_2229_;
v___y_2143_ = v___y_2203_;
v___y_2144_ = v___y_2200_;
v___y_2145_ = v___y_2206_;
v___y_2146_ = v___x_2231_;
v___y_2147_ = v___y_2205_;
v___y_2148_ = v_hasTrace_2220_;
v___y_2149_ = v_options_2219_;
v___y_2150_ = v___y_2208_;
v___y_2151_ = v___x_2237_;
v___y_2152_ = v___y_2210_;
v___y_2153_ = v___x_2228_;
v___y_2154_ = v___y_2209_;
v___y_2155_ = v___y_2202_;
v___y_2156_ = v___y_2199_;
goto v___jp_2136_;
}
}
}
}
else
{
lean_object* v___x_2239_; uint8_t v_isShared_2240_; uint8_t v_isSharedCheck_2245_; 
v_isSharedCheck_2245_ = !lean_is_exclusive(v___x_2213_);
if (v_isSharedCheck_2245_ == 0)
{
lean_object* v_unused_2246_; 
v_unused_2246_ = lean_ctor_get(v___x_2213_, 0);
lean_dec(v_unused_2246_);
v___x_2239_ = v___x_2213_;
v_isShared_2240_ = v_isSharedCheck_2245_;
goto v_resetjp_2238_;
}
else
{
lean_dec(v___x_2213_);
v___x_2239_ = lean_box(0);
v_isShared_2240_ = v_isSharedCheck_2245_;
goto v_resetjp_2238_;
}
v_resetjp_2238_:
{
lean_object* v___x_2241_; lean_object* v___x_2243_; 
v___x_2241_ = lean_box(v___y_2199_);
if (v_isShared_2240_ == 0)
{
lean_ctor_set(v___x_2239_, 0, v___x_2241_);
v___x_2243_ = v___x_2239_;
goto v_reusejp_2242_;
}
else
{
lean_object* v_reuseFailAlloc_2244_; 
v_reuseFailAlloc_2244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2244_, 0, v___x_2241_);
v___x_2243_ = v_reuseFailAlloc_2244_;
goto v_reusejp_2242_;
}
v_reusejp_2242_:
{
return v___x_2243_;
}
}
}
}
else
{
return v___x_2213_;
}
}
v___jp_2247_:
{
if (lean_obj_tag(v___y_2261_) == 0)
{
lean_object* v_a_2262_; lean_object* v___x_2264_; uint8_t v_isShared_2265_; uint8_t v_isSharedCheck_2271_; 
v_a_2262_ = lean_ctor_get(v___y_2261_, 0);
v_isSharedCheck_2271_ = !lean_is_exclusive(v___y_2261_);
if (v_isSharedCheck_2271_ == 0)
{
v___x_2264_ = v___y_2261_;
v_isShared_2265_ = v_isSharedCheck_2271_;
goto v_resetjp_2263_;
}
else
{
lean_inc(v_a_2262_);
lean_dec(v___y_2261_);
v___x_2264_ = lean_box(0);
v_isShared_2265_ = v_isSharedCheck_2271_;
goto v_resetjp_2263_;
}
v_resetjp_2263_:
{
uint8_t v___x_2266_; 
v___x_2266_ = lean_unbox(v_a_2262_);
lean_dec(v_a_2262_);
if (v___x_2266_ == 0)
{
lean_del_object(v___x_2264_);
v___y_2198_ = v___y_2250_;
v___y_2199_ = v___y_2259_;
v___y_2200_ = v___y_2253_;
v___y_2201_ = v___y_2256_;
v___y_2202_ = v___y_2248_;
v___y_2203_ = v___y_2252_;
v___y_2204_ = v___y_2257_;
v___y_2205_ = v___y_2260_;
v___y_2206_ = v___y_2251_;
v___y_2207_ = v___y_2249_;
v___y_2208_ = v___y_2254_;
v___y_2209_ = v___y_2258_;
v___y_2210_ = v___y_2255_;
goto v___jp_2197_;
}
else
{
lean_object* v___x_2267_; lean_object* v___x_2269_; 
v___x_2267_ = lean_box(v___y_2259_);
if (v_isShared_2265_ == 0)
{
lean_ctor_set(v___x_2264_, 0, v___x_2267_);
v___x_2269_ = v___x_2264_;
goto v_reusejp_2268_;
}
else
{
lean_object* v_reuseFailAlloc_2270_; 
v_reuseFailAlloc_2270_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2270_, 0, v___x_2267_);
v___x_2269_ = v_reuseFailAlloc_2270_;
goto v_reusejp_2268_;
}
v_reusejp_2268_:
{
return v___x_2269_;
}
}
}
}
else
{
return v___y_2261_;
}
}
v___jp_2272_:
{
lean_object* v___x_2295_; double v___x_2296_; double v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; 
v___x_2295_ = lean_io_get_num_heartbeats();
v___x_2296_ = lean_float_of_nat(v___y_2273_);
lean_dec(v___y_2273_);
v___x_2297_ = lean_float_of_nat(v___x_2295_);
lean_dec(v___x_2295_);
v___x_2298_ = lean_box_float(v___x_2296_);
v___x_2299_ = lean_box_float(v___x_2297_);
v___x_2300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2300_, 0, v___x_2298_);
lean_ctor_set(v___x_2300_, 1, v___x_2299_);
v___x_2301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2301_, 0, v_a_2294_);
lean_ctor_set(v___x_2301_, 1, v___x_2300_);
lean_inc_ref(v___y_2281_);
lean_inc(v___y_2287_);
v___x_2302_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2287_, v___y_2284_, v___y_2281_, v___y_2276_, v___y_2283_, v___y_2291_, v___y_2274_, v___x_2301_, v___y_2282_, v___y_2288_, v___y_2275_, v___y_2280_, v___y_2289_, v___y_2293_, v___y_2279_, v___y_2278_, v___y_2285_, v___y_2290_, v___y_2286_);
v___y_2248_ = v___y_2275_;
v___y_2249_ = v___y_2278_;
v___y_2250_ = v___y_2277_;
v___y_2251_ = v___y_2279_;
v___y_2252_ = v___y_2280_;
v___y_2253_ = v___y_2282_;
v___y_2254_ = v___y_2285_;
v___y_2255_ = v___y_2286_;
v___y_2256_ = v___y_2288_;
v___y_2257_ = v___y_2289_;
v___y_2258_ = v___y_2290_;
v___y_2259_ = v___y_2292_;
v___y_2260_ = v___y_2293_;
v___y_2261_ = v___x_2302_;
goto v___jp_2247_;
}
v___jp_2303_:
{
lean_object* v___x_2326_; double v___x_2327_; double v___x_2328_; double v___x_2329_; double v___x_2330_; double v___x_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; 
v___x_2326_ = lean_io_mono_nanos_now();
v___x_2327_ = lean_float_of_nat(v___y_2306_);
lean_dec(v___y_2306_);
v___x_2328_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_2329_ = lean_float_div(v___x_2327_, v___x_2328_);
v___x_2330_ = lean_float_of_nat(v___x_2326_);
lean_dec(v___x_2326_);
v___x_2331_ = lean_float_div(v___x_2330_, v___x_2328_);
v___x_2332_ = lean_box_float(v___x_2329_);
v___x_2333_ = lean_box_float(v___x_2331_);
v___x_2334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2334_, 0, v___x_2332_);
lean_ctor_set(v___x_2334_, 1, v___x_2333_);
v___x_2335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2335_, 0, v_a_2325_);
lean_ctor_set(v___x_2335_, 1, v___x_2334_);
lean_inc_ref(v___y_2312_);
lean_inc(v___y_2318_);
v___x_2336_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2318_, v___y_2315_, v___y_2312_, v___y_2307_, v___y_2314_, v___y_2322_, v___y_2304_, v___x_2335_, v___y_2313_, v___y_2319_, v___y_2305_, v___y_2311_, v___y_2320_, v___y_2324_, v___y_2310_, v___y_2309_, v___y_2316_, v___y_2321_, v___y_2317_);
v___y_2248_ = v___y_2305_;
v___y_2249_ = v___y_2309_;
v___y_2250_ = v___y_2308_;
v___y_2251_ = v___y_2310_;
v___y_2252_ = v___y_2311_;
v___y_2253_ = v___y_2313_;
v___y_2254_ = v___y_2316_;
v___y_2255_ = v___y_2317_;
v___y_2256_ = v___y_2319_;
v___y_2257_ = v___y_2320_;
v___y_2258_ = v___y_2321_;
v___y_2259_ = v___y_2323_;
v___y_2260_ = v___y_2324_;
v___y_2261_ = v___x_2336_;
goto v___jp_2247_;
}
v___jp_2337_:
{
lean_object* v___x_2358_; lean_object* v_a_2359_; lean_object* v___x_2360_; uint8_t v___x_2361_; 
v___x_2358_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2350_);
v_a_2359_ = lean_ctor_get(v___x_2358_, 0);
lean_inc(v_a_2359_);
lean_dec_ref(v___x_2358_);
v___x_2360_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2361_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2340_, v___x_2360_);
if (v___x_2361_ == 0)
{
lean_object* v___x_2362_; lean_object* v___x_2363_; 
v___x_2362_ = lean_io_mono_nanos_now();
lean_inc(v___y_2350_);
lean_inc_ref(v___y_2355_);
lean_inc(v___y_2349_);
lean_inc_ref(v___y_2342_);
lean_inc(v___y_2343_);
lean_inc_ref(v___y_2357_);
lean_inc(v___y_2353_);
lean_inc_ref(v___y_2344_);
lean_inc(v___y_2339_);
lean_inc(v___y_2354_);
lean_inc_ref(v___y_2346_);
v___x_2363_ = lean_apply_12(v___y_2352_, v___y_2346_, v___y_2354_, v___y_2339_, v___y_2344_, v___y_2353_, v___y_2357_, v___y_2343_, v___y_2342_, v___y_2349_, v___y_2355_, v___y_2350_, lean_box(0));
if (lean_obj_tag(v___x_2363_) == 0)
{
lean_object* v_a_2364_; lean_object* v___x_2366_; uint8_t v_isShared_2367_; uint8_t v_isSharedCheck_2371_; 
v_a_2364_ = lean_ctor_get(v___x_2363_, 0);
v_isSharedCheck_2371_ = !lean_is_exclusive(v___x_2363_);
if (v_isSharedCheck_2371_ == 0)
{
v___x_2366_ = v___x_2363_;
v_isShared_2367_ = v_isSharedCheck_2371_;
goto v_resetjp_2365_;
}
else
{
lean_inc(v_a_2364_);
lean_dec(v___x_2363_);
v___x_2366_ = lean_box(0);
v_isShared_2367_ = v_isSharedCheck_2371_;
goto v_resetjp_2365_;
}
v_resetjp_2365_:
{
lean_object* v___x_2369_; 
if (v_isShared_2367_ == 0)
{
lean_ctor_set_tag(v___x_2366_, 1);
v___x_2369_ = v___x_2366_;
goto v_reusejp_2368_;
}
else
{
lean_object* v_reuseFailAlloc_2370_; 
v_reuseFailAlloc_2370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2370_, 0, v_a_2364_);
v___x_2369_ = v_reuseFailAlloc_2370_;
goto v_reusejp_2368_;
}
v_reusejp_2368_:
{
v___y_2304_ = v___y_2338_;
v___y_2305_ = v___y_2339_;
v___y_2306_ = v___x_2362_;
v___y_2307_ = v___y_2340_;
v___y_2308_ = v___y_2341_;
v___y_2309_ = v___y_2342_;
v___y_2310_ = v___y_2343_;
v___y_2311_ = v___y_2344_;
v___y_2312_ = v___y_2345_;
v___y_2313_ = v___y_2346_;
v___y_2314_ = v___y_2347_;
v___y_2315_ = v___y_2348_;
v___y_2316_ = v___y_2349_;
v___y_2317_ = v___y_2350_;
v___y_2318_ = v___y_2351_;
v___y_2319_ = v___y_2354_;
v___y_2320_ = v___y_2353_;
v___y_2321_ = v___y_2355_;
v___y_2322_ = v_a_2359_;
v___y_2323_ = v___y_2356_;
v___y_2324_ = v___y_2357_;
v_a_2325_ = v___x_2369_;
goto v___jp_2303_;
}
}
}
else
{
lean_object* v_a_2372_; lean_object* v___x_2374_; uint8_t v_isShared_2375_; uint8_t v_isSharedCheck_2379_; 
v_a_2372_ = lean_ctor_get(v___x_2363_, 0);
v_isSharedCheck_2379_ = !lean_is_exclusive(v___x_2363_);
if (v_isSharedCheck_2379_ == 0)
{
v___x_2374_ = v___x_2363_;
v_isShared_2375_ = v_isSharedCheck_2379_;
goto v_resetjp_2373_;
}
else
{
lean_inc(v_a_2372_);
lean_dec(v___x_2363_);
v___x_2374_ = lean_box(0);
v_isShared_2375_ = v_isSharedCheck_2379_;
goto v_resetjp_2373_;
}
v_resetjp_2373_:
{
lean_object* v___x_2377_; 
if (v_isShared_2375_ == 0)
{
lean_ctor_set_tag(v___x_2374_, 0);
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
v___y_2304_ = v___y_2338_;
v___y_2305_ = v___y_2339_;
v___y_2306_ = v___x_2362_;
v___y_2307_ = v___y_2340_;
v___y_2308_ = v___y_2341_;
v___y_2309_ = v___y_2342_;
v___y_2310_ = v___y_2343_;
v___y_2311_ = v___y_2344_;
v___y_2312_ = v___y_2345_;
v___y_2313_ = v___y_2346_;
v___y_2314_ = v___y_2347_;
v___y_2315_ = v___y_2348_;
v___y_2316_ = v___y_2349_;
v___y_2317_ = v___y_2350_;
v___y_2318_ = v___y_2351_;
v___y_2319_ = v___y_2354_;
v___y_2320_ = v___y_2353_;
v___y_2321_ = v___y_2355_;
v___y_2322_ = v_a_2359_;
v___y_2323_ = v___y_2356_;
v___y_2324_ = v___y_2357_;
v_a_2325_ = v___x_2377_;
goto v___jp_2303_;
}
}
}
}
else
{
lean_object* v___x_2380_; lean_object* v___x_2381_; 
v___x_2380_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2350_);
lean_inc_ref(v___y_2355_);
lean_inc(v___y_2349_);
lean_inc_ref(v___y_2342_);
lean_inc(v___y_2343_);
lean_inc_ref(v___y_2357_);
lean_inc(v___y_2353_);
lean_inc_ref(v___y_2344_);
lean_inc(v___y_2339_);
lean_inc(v___y_2354_);
lean_inc_ref(v___y_2346_);
v___x_2381_ = lean_apply_12(v___y_2352_, v___y_2346_, v___y_2354_, v___y_2339_, v___y_2344_, v___y_2353_, v___y_2357_, v___y_2343_, v___y_2342_, v___y_2349_, v___y_2355_, v___y_2350_, lean_box(0));
if (lean_obj_tag(v___x_2381_) == 0)
{
lean_object* v_a_2382_; lean_object* v___x_2384_; uint8_t v_isShared_2385_; uint8_t v_isSharedCheck_2389_; 
v_a_2382_ = lean_ctor_get(v___x_2381_, 0);
v_isSharedCheck_2389_ = !lean_is_exclusive(v___x_2381_);
if (v_isSharedCheck_2389_ == 0)
{
v___x_2384_ = v___x_2381_;
v_isShared_2385_ = v_isSharedCheck_2389_;
goto v_resetjp_2383_;
}
else
{
lean_inc(v_a_2382_);
lean_dec(v___x_2381_);
v___x_2384_ = lean_box(0);
v_isShared_2385_ = v_isSharedCheck_2389_;
goto v_resetjp_2383_;
}
v_resetjp_2383_:
{
lean_object* v___x_2387_; 
if (v_isShared_2385_ == 0)
{
lean_ctor_set_tag(v___x_2384_, 1);
v___x_2387_ = v___x_2384_;
goto v_reusejp_2386_;
}
else
{
lean_object* v_reuseFailAlloc_2388_; 
v_reuseFailAlloc_2388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2388_, 0, v_a_2382_);
v___x_2387_ = v_reuseFailAlloc_2388_;
goto v_reusejp_2386_;
}
v_reusejp_2386_:
{
v___y_2273_ = v___x_2380_;
v___y_2274_ = v___y_2338_;
v___y_2275_ = v___y_2339_;
v___y_2276_ = v___y_2340_;
v___y_2277_ = v___y_2341_;
v___y_2278_ = v___y_2342_;
v___y_2279_ = v___y_2343_;
v___y_2280_ = v___y_2344_;
v___y_2281_ = v___y_2345_;
v___y_2282_ = v___y_2346_;
v___y_2283_ = v___y_2347_;
v___y_2284_ = v___y_2348_;
v___y_2285_ = v___y_2349_;
v___y_2286_ = v___y_2350_;
v___y_2287_ = v___y_2351_;
v___y_2288_ = v___y_2354_;
v___y_2289_ = v___y_2353_;
v___y_2290_ = v___y_2355_;
v___y_2291_ = v_a_2359_;
v___y_2292_ = v___y_2356_;
v___y_2293_ = v___y_2357_;
v_a_2294_ = v___x_2387_;
goto v___jp_2272_;
}
}
}
else
{
lean_object* v_a_2390_; lean_object* v___x_2392_; uint8_t v_isShared_2393_; uint8_t v_isSharedCheck_2397_; 
v_a_2390_ = lean_ctor_get(v___x_2381_, 0);
v_isSharedCheck_2397_ = !lean_is_exclusive(v___x_2381_);
if (v_isSharedCheck_2397_ == 0)
{
v___x_2392_ = v___x_2381_;
v_isShared_2393_ = v_isSharedCheck_2397_;
goto v_resetjp_2391_;
}
else
{
lean_inc(v_a_2390_);
lean_dec(v___x_2381_);
v___x_2392_ = lean_box(0);
v_isShared_2393_ = v_isSharedCheck_2397_;
goto v_resetjp_2391_;
}
v_resetjp_2391_:
{
lean_object* v___x_2395_; 
if (v_isShared_2393_ == 0)
{
lean_ctor_set_tag(v___x_2392_, 0);
v___x_2395_ = v___x_2392_;
goto v_reusejp_2394_;
}
else
{
lean_object* v_reuseFailAlloc_2396_; 
v_reuseFailAlloc_2396_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2396_, 0, v_a_2390_);
v___x_2395_ = v_reuseFailAlloc_2396_;
goto v_reusejp_2394_;
}
v_reusejp_2394_:
{
v___y_2273_ = v___x_2380_;
v___y_2274_ = v___y_2338_;
v___y_2275_ = v___y_2339_;
v___y_2276_ = v___y_2340_;
v___y_2277_ = v___y_2341_;
v___y_2278_ = v___y_2342_;
v___y_2279_ = v___y_2343_;
v___y_2280_ = v___y_2344_;
v___y_2281_ = v___y_2345_;
v___y_2282_ = v___y_2346_;
v___y_2283_ = v___y_2347_;
v___y_2284_ = v___y_2348_;
v___y_2285_ = v___y_2349_;
v___y_2286_ = v___y_2350_;
v___y_2287_ = v___y_2351_;
v___y_2288_ = v___y_2354_;
v___y_2289_ = v___y_2353_;
v___y_2290_ = v___y_2355_;
v___y_2291_ = v_a_2359_;
v___y_2292_ = v___y_2356_;
v___y_2293_ = v___y_2357_;
v_a_2294_ = v___x_2395_;
goto v___jp_2272_;
}
}
}
}
}
v___jp_2398_:
{
if (v_fixedInt_2400_ == 0)
{
v___y_2198_ = v___y_2399_;
v___y_2199_ = v___y_2401_;
v___y_2200_ = v___y_2402_;
v___y_2201_ = v___y_2403_;
v___y_2202_ = v___y_2404_;
v___y_2203_ = v___y_2405_;
v___y_2204_ = v___y_2406_;
v___y_2205_ = v___y_2407_;
v___y_2206_ = v___y_2408_;
v___y_2207_ = v___y_2409_;
v___y_2208_ = v___y_2410_;
v___y_2209_ = v___y_2411_;
v___y_2210_ = v___y_2412_;
goto v___jp_2197_;
}
else
{
lean_object* v___x_2413_; lean_object* v_toCold_2414_; lean_object* v_options_2415_; uint8_t v_hasTrace_2416_; 
v___x_2413_ = l_Lean_Meta_Tactic_BVDecide_Normalize_intToBitVecPass;
v_toCold_2414_ = lean_ctor_get(v___y_2411_, 0);
v_options_2415_ = lean_ctor_get(v_toCold_2414_, 2);
v_hasTrace_2416_ = lean_ctor_get_uint8(v_options_2415_, sizeof(void*)*1);
if (v_hasTrace_2416_ == 0)
{
lean_object* v_run_x27_2417_; lean_object* v___x_2418_; 
v_run_x27_2417_ = lean_ctor_get(v___x_2413_, 1);
lean_inc_ref(v_run_x27_2417_);
lean_inc(v___y_2412_);
lean_inc_ref(v___y_2411_);
lean_inc(v___y_2410_);
lean_inc_ref(v___y_2409_);
lean_inc(v___y_2408_);
lean_inc_ref(v___y_2407_);
lean_inc(v___y_2406_);
lean_inc_ref(v___y_2405_);
lean_inc(v___y_2404_);
lean_inc(v___y_2403_);
lean_inc_ref(v___y_2402_);
v___x_2418_ = lean_apply_12(v_run_x27_2417_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_, v___y_2410_, v___y_2411_, v___y_2412_, lean_box(0));
v___y_2248_ = v___y_2404_;
v___y_2249_ = v___y_2409_;
v___y_2250_ = v___y_2399_;
v___y_2251_ = v___y_2408_;
v___y_2252_ = v___y_2405_;
v___y_2253_ = v___y_2402_;
v___y_2254_ = v___y_2410_;
v___y_2255_ = v___y_2412_;
v___y_2256_ = v___y_2403_;
v___y_2257_ = v___y_2406_;
v___y_2258_ = v___y_2411_;
v___y_2259_ = v___y_2401_;
v___y_2260_ = v___y_2407_;
v___y_2261_ = v___x_2418_;
goto v___jp_2247_;
}
else
{
lean_object* v_name_2419_; lean_object* v_run_x27_2420_; lean_object* v_inheritedTraceOptions_2421_; lean_object* v___f_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; uint8_t v___x_2426_; 
v_name_2419_ = lean_ctor_get(v___x_2413_, 0);
v_run_x27_2420_ = lean_ctor_get(v___x_2413_, 1);
v_inheritedTraceOptions_2421_ = lean_ctor_get(v_toCold_2414_, 11);
lean_inc(v_name_2419_);
v___f_2422_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2422_, 0, v_name_2419_);
v___x_2423_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2424_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_2425_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2426_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2421_, v_options_2415_, v___x_2425_);
if (v___x_2426_ == 0)
{
lean_object* v___x_2427_; uint8_t v___x_2428_; 
v___x_2427_ = l_Lean_trace_profiler;
v___x_2428_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2415_, v___x_2427_);
if (v___x_2428_ == 0)
{
lean_object* v___x_2429_; 
lean_dec_ref(v___f_2422_);
lean_inc_ref(v_run_x27_2420_);
lean_inc(v___y_2412_);
lean_inc_ref(v___y_2411_);
lean_inc(v___y_2410_);
lean_inc_ref(v___y_2409_);
lean_inc(v___y_2408_);
lean_inc_ref(v___y_2407_);
lean_inc(v___y_2406_);
lean_inc_ref(v___y_2405_);
lean_inc(v___y_2404_);
lean_inc(v___y_2403_);
lean_inc_ref(v___y_2402_);
v___x_2429_ = lean_apply_12(v_run_x27_2420_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_, v___y_2410_, v___y_2411_, v___y_2412_, lean_box(0));
v___y_2248_ = v___y_2404_;
v___y_2249_ = v___y_2409_;
v___y_2250_ = v___y_2399_;
v___y_2251_ = v___y_2408_;
v___y_2252_ = v___y_2405_;
v___y_2253_ = v___y_2402_;
v___y_2254_ = v___y_2410_;
v___y_2255_ = v___y_2412_;
v___y_2256_ = v___y_2403_;
v___y_2257_ = v___y_2406_;
v___y_2258_ = v___y_2411_;
v___y_2259_ = v___y_2401_;
v___y_2260_ = v___y_2407_;
v___y_2261_ = v___x_2429_;
goto v___jp_2247_;
}
else
{
lean_inc_ref(v_run_x27_2420_);
v___y_2338_ = v___f_2422_;
v___y_2339_ = v___y_2404_;
v___y_2340_ = v_options_2415_;
v___y_2341_ = v___y_2399_;
v___y_2342_ = v___y_2409_;
v___y_2343_ = v___y_2408_;
v___y_2344_ = v___y_2405_;
v___y_2345_ = v___x_2424_;
v___y_2346_ = v___y_2402_;
v___y_2347_ = v___x_2426_;
v___y_2348_ = v_hasTrace_2416_;
v___y_2349_ = v___y_2410_;
v___y_2350_ = v___y_2412_;
v___y_2351_ = v___x_2423_;
v___y_2352_ = v_run_x27_2420_;
v___y_2353_ = v___y_2406_;
v___y_2354_ = v___y_2403_;
v___y_2355_ = v___y_2411_;
v___y_2356_ = v___y_2401_;
v___y_2357_ = v___y_2407_;
goto v___jp_2337_;
}
}
else
{
lean_inc_ref(v_run_x27_2420_);
v___y_2338_ = v___f_2422_;
v___y_2339_ = v___y_2404_;
v___y_2340_ = v_options_2415_;
v___y_2341_ = v___y_2399_;
v___y_2342_ = v___y_2409_;
v___y_2343_ = v___y_2408_;
v___y_2344_ = v___y_2405_;
v___y_2345_ = v___x_2424_;
v___y_2346_ = v___y_2402_;
v___y_2347_ = v___x_2426_;
v___y_2348_ = v_hasTrace_2416_;
v___y_2349_ = v___y_2410_;
v___y_2350_ = v___y_2412_;
v___y_2351_ = v___x_2423_;
v___y_2352_ = v_run_x27_2420_;
v___y_2353_ = v___y_2406_;
v___y_2354_ = v___y_2403_;
v___y_2355_ = v___y_2411_;
v___y_2356_ = v___y_2401_;
v___y_2357_ = v___y_2407_;
goto v___jp_2337_;
}
}
}
}
v___jp_2430_:
{
if (lean_obj_tag(v___y_2444_) == 0)
{
lean_object* v_a_2445_; lean_object* v___x_2447_; uint8_t v_isShared_2448_; uint8_t v_isSharedCheck_2455_; 
v_a_2445_ = lean_ctor_get(v___y_2444_, 0);
v_isSharedCheck_2455_ = !lean_is_exclusive(v___y_2444_);
if (v_isSharedCheck_2455_ == 0)
{
v___x_2447_ = v___y_2444_;
v_isShared_2448_ = v_isSharedCheck_2455_;
goto v_resetjp_2446_;
}
else
{
lean_inc(v_a_2445_);
lean_dec(v___y_2444_);
v___x_2447_ = lean_box(0);
v_isShared_2448_ = v_isSharedCheck_2455_;
goto v_resetjp_2446_;
}
v_resetjp_2446_:
{
uint8_t v___x_2449_; 
v___x_2449_ = lean_unbox(v_a_2445_);
lean_dec(v_a_2445_);
if (v___x_2449_ == 0)
{
uint8_t v_fixedInt_2450_; 
lean_del_object(v___x_2447_);
v_fixedInt_2450_ = lean_ctor_get_uint8(v___y_2433_, sizeof(void*)*3 + 6);
v___y_2399_ = v___y_2433_;
v_fixedInt_2400_ = v_fixedInt_2450_;
v___y_2401_ = v___y_2441_;
v___y_2402_ = v___y_2440_;
v___y_2403_ = v___y_2431_;
v___y_2404_ = v___y_2443_;
v___y_2405_ = v___y_2438_;
v___y_2406_ = v___y_2437_;
v___y_2407_ = v___y_2442_;
v___y_2408_ = v___y_2435_;
v___y_2409_ = v___y_2439_;
v___y_2410_ = v___y_2436_;
v___y_2411_ = v___y_2432_;
v___y_2412_ = v___y_2434_;
goto v___jp_2398_;
}
else
{
lean_object* v___x_2451_; lean_object* v___x_2453_; 
v___x_2451_ = lean_box(v___y_2441_);
if (v_isShared_2448_ == 0)
{
lean_ctor_set(v___x_2447_, 0, v___x_2451_);
v___x_2453_ = v___x_2447_;
goto v_reusejp_2452_;
}
else
{
lean_object* v_reuseFailAlloc_2454_; 
v_reuseFailAlloc_2454_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2454_, 0, v___x_2451_);
v___x_2453_ = v_reuseFailAlloc_2454_;
goto v_reusejp_2452_;
}
v_reusejp_2452_:
{
return v___x_2453_;
}
}
}
}
else
{
return v___y_2444_;
}
}
v___jp_2456_:
{
lean_object* v___x_2479_; double v___x_2480_; double v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; 
v___x_2479_ = lean_io_get_num_heartbeats();
v___x_2480_ = lean_float_of_nat(v___y_2458_);
lean_dec(v___y_2458_);
v___x_2481_ = lean_float_of_nat(v___x_2479_);
lean_dec(v___x_2479_);
v___x_2482_ = lean_box_float(v___x_2480_);
v___x_2483_ = lean_box_float(v___x_2481_);
v___x_2484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2484_, 0, v___x_2482_);
lean_ctor_set(v___x_2484_, 1, v___x_2483_);
v___x_2485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2485_, 0, v_a_2478_);
lean_ctor_set(v___x_2485_, 1, v___x_2484_);
lean_inc_ref(v___y_2457_);
lean_inc(v___y_2466_);
v___x_2486_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2466_, v___y_2467_, v___y_2457_, v___y_2468_, v___y_2461_, v___y_2463_, v___y_2459_, v___x_2485_, v___y_2475_, v___y_2460_, v___y_2477_, v___y_2473_, v___y_2471_, v___y_2476_, v___y_2469_, v___y_2472_, v___y_2470_, v___y_2462_, v___y_2465_);
v___y_2431_ = v___y_2460_;
v___y_2432_ = v___y_2462_;
v___y_2433_ = v___y_2464_;
v___y_2434_ = v___y_2465_;
v___y_2435_ = v___y_2469_;
v___y_2436_ = v___y_2470_;
v___y_2437_ = v___y_2471_;
v___y_2438_ = v___y_2473_;
v___y_2439_ = v___y_2472_;
v___y_2440_ = v___y_2475_;
v___y_2441_ = v___y_2474_;
v___y_2442_ = v___y_2476_;
v___y_2443_ = v___y_2477_;
v___y_2444_ = v___x_2486_;
goto v___jp_2430_;
}
v___jp_2487_:
{
lean_object* v___x_2510_; double v___x_2511_; double v___x_2512_; double v___x_2513_; double v___x_2514_; double v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; 
v___x_2510_ = lean_io_mono_nanos_now();
v___x_2511_ = lean_float_of_nat(v___y_2497_);
lean_dec(v___y_2497_);
v___x_2512_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_2513_ = lean_float_div(v___x_2511_, v___x_2512_);
v___x_2514_ = lean_float_of_nat(v___x_2510_);
lean_dec(v___x_2510_);
v___x_2515_ = lean_float_div(v___x_2514_, v___x_2512_);
v___x_2516_ = lean_box_float(v___x_2513_);
v___x_2517_ = lean_box_float(v___x_2515_);
v___x_2518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2518_, 0, v___x_2516_);
lean_ctor_set(v___x_2518_, 1, v___x_2517_);
v___x_2519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2519_, 0, v_a_2509_);
lean_ctor_set(v___x_2519_, 1, v___x_2518_);
lean_inc_ref(v___y_2488_);
lean_inc(v___y_2496_);
v___x_2520_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2496_, v___y_2498_, v___y_2488_, v___y_2499_, v___y_2491_, v___y_2493_, v___y_2489_, v___x_2519_, v___y_2506_, v___y_2490_, v___y_2508_, v___y_2504_, v___y_2502_, v___y_2507_, v___y_2500_, v___y_2503_, v___y_2501_, v___y_2492_, v___y_2495_);
v___y_2431_ = v___y_2490_;
v___y_2432_ = v___y_2492_;
v___y_2433_ = v___y_2494_;
v___y_2434_ = v___y_2495_;
v___y_2435_ = v___y_2500_;
v___y_2436_ = v___y_2501_;
v___y_2437_ = v___y_2502_;
v___y_2438_ = v___y_2504_;
v___y_2439_ = v___y_2503_;
v___y_2440_ = v___y_2506_;
v___y_2441_ = v___y_2505_;
v___y_2442_ = v___y_2507_;
v___y_2443_ = v___y_2508_;
v___y_2444_ = v___x_2520_;
goto v___jp_2430_;
}
v___jp_2521_:
{
lean_object* v___x_2542_; lean_object* v_a_2543_; lean_object* v___x_2544_; uint8_t v___x_2545_; 
v___x_2542_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2529_);
v_a_2543_ = lean_ctor_get(v___x_2542_, 0);
lean_inc(v_a_2543_);
lean_dec_ref(v___x_2542_);
v___x_2544_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2545_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2531_, v___x_2544_);
if (v___x_2545_ == 0)
{
lean_object* v___x_2546_; lean_object* v___x_2547_; 
v___x_2546_ = lean_io_mono_nanos_now();
lean_inc(v___y_2529_);
lean_inc_ref(v___y_2527_);
lean_inc(v___y_2534_);
lean_inc_ref(v___y_2537_);
lean_inc(v___y_2533_);
lean_inc_ref(v___y_2540_);
lean_inc(v___y_2535_);
lean_inc_ref(v___y_2536_);
lean_inc(v___y_2541_);
lean_inc(v___y_2525_);
lean_inc_ref(v___y_2538_);
v___x_2547_ = lean_apply_12(v___y_2523_, v___y_2538_, v___y_2525_, v___y_2541_, v___y_2536_, v___y_2535_, v___y_2540_, v___y_2533_, v___y_2537_, v___y_2534_, v___y_2527_, v___y_2529_, lean_box(0));
if (lean_obj_tag(v___x_2547_) == 0)
{
lean_object* v_a_2548_; lean_object* v___x_2550_; uint8_t v_isShared_2551_; uint8_t v_isSharedCheck_2555_; 
v_a_2548_ = lean_ctor_get(v___x_2547_, 0);
v_isSharedCheck_2555_ = !lean_is_exclusive(v___x_2547_);
if (v_isSharedCheck_2555_ == 0)
{
v___x_2550_ = v___x_2547_;
v_isShared_2551_ = v_isSharedCheck_2555_;
goto v_resetjp_2549_;
}
else
{
lean_inc(v_a_2548_);
lean_dec(v___x_2547_);
v___x_2550_ = lean_box(0);
v_isShared_2551_ = v_isSharedCheck_2555_;
goto v_resetjp_2549_;
}
v_resetjp_2549_:
{
lean_object* v___x_2553_; 
if (v_isShared_2551_ == 0)
{
lean_ctor_set_tag(v___x_2550_, 1);
v___x_2553_ = v___x_2550_;
goto v_reusejp_2552_;
}
else
{
lean_object* v_reuseFailAlloc_2554_; 
v_reuseFailAlloc_2554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2554_, 0, v_a_2548_);
v___x_2553_ = v_reuseFailAlloc_2554_;
goto v_reusejp_2552_;
}
v_reusejp_2552_:
{
v___y_2488_ = v___y_2522_;
v___y_2489_ = v___y_2524_;
v___y_2490_ = v___y_2525_;
v___y_2491_ = v___y_2526_;
v___y_2492_ = v___y_2527_;
v___y_2493_ = v_a_2543_;
v___y_2494_ = v___y_2528_;
v___y_2495_ = v___y_2529_;
v___y_2496_ = v___y_2530_;
v___y_2497_ = v___x_2546_;
v___y_2498_ = v___y_2532_;
v___y_2499_ = v___y_2531_;
v___y_2500_ = v___y_2533_;
v___y_2501_ = v___y_2534_;
v___y_2502_ = v___y_2535_;
v___y_2503_ = v___y_2537_;
v___y_2504_ = v___y_2536_;
v___y_2505_ = v___y_2539_;
v___y_2506_ = v___y_2538_;
v___y_2507_ = v___y_2540_;
v___y_2508_ = v___y_2541_;
v_a_2509_ = v___x_2553_;
goto v___jp_2487_;
}
}
}
else
{
lean_object* v_a_2556_; lean_object* v___x_2558_; uint8_t v_isShared_2559_; uint8_t v_isSharedCheck_2563_; 
v_a_2556_ = lean_ctor_get(v___x_2547_, 0);
v_isSharedCheck_2563_ = !lean_is_exclusive(v___x_2547_);
if (v_isSharedCheck_2563_ == 0)
{
v___x_2558_ = v___x_2547_;
v_isShared_2559_ = v_isSharedCheck_2563_;
goto v_resetjp_2557_;
}
else
{
lean_inc(v_a_2556_);
lean_dec(v___x_2547_);
v___x_2558_ = lean_box(0);
v_isShared_2559_ = v_isSharedCheck_2563_;
goto v_resetjp_2557_;
}
v_resetjp_2557_:
{
lean_object* v___x_2561_; 
if (v_isShared_2559_ == 0)
{
lean_ctor_set_tag(v___x_2558_, 0);
v___x_2561_ = v___x_2558_;
goto v_reusejp_2560_;
}
else
{
lean_object* v_reuseFailAlloc_2562_; 
v_reuseFailAlloc_2562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2562_, 0, v_a_2556_);
v___x_2561_ = v_reuseFailAlloc_2562_;
goto v_reusejp_2560_;
}
v_reusejp_2560_:
{
v___y_2488_ = v___y_2522_;
v___y_2489_ = v___y_2524_;
v___y_2490_ = v___y_2525_;
v___y_2491_ = v___y_2526_;
v___y_2492_ = v___y_2527_;
v___y_2493_ = v_a_2543_;
v___y_2494_ = v___y_2528_;
v___y_2495_ = v___y_2529_;
v___y_2496_ = v___y_2530_;
v___y_2497_ = v___x_2546_;
v___y_2498_ = v___y_2532_;
v___y_2499_ = v___y_2531_;
v___y_2500_ = v___y_2533_;
v___y_2501_ = v___y_2534_;
v___y_2502_ = v___y_2535_;
v___y_2503_ = v___y_2537_;
v___y_2504_ = v___y_2536_;
v___y_2505_ = v___y_2539_;
v___y_2506_ = v___y_2538_;
v___y_2507_ = v___y_2540_;
v___y_2508_ = v___y_2541_;
v_a_2509_ = v___x_2561_;
goto v___jp_2487_;
}
}
}
}
else
{
lean_object* v___x_2564_; lean_object* v___x_2565_; 
v___x_2564_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2529_);
lean_inc_ref(v___y_2527_);
lean_inc(v___y_2534_);
lean_inc_ref(v___y_2537_);
lean_inc(v___y_2533_);
lean_inc_ref(v___y_2540_);
lean_inc(v___y_2535_);
lean_inc_ref(v___y_2536_);
lean_inc(v___y_2541_);
lean_inc(v___y_2525_);
lean_inc_ref(v___y_2538_);
v___x_2565_ = lean_apply_12(v___y_2523_, v___y_2538_, v___y_2525_, v___y_2541_, v___y_2536_, v___y_2535_, v___y_2540_, v___y_2533_, v___y_2537_, v___y_2534_, v___y_2527_, v___y_2529_, lean_box(0));
if (lean_obj_tag(v___x_2565_) == 0)
{
lean_object* v_a_2566_; lean_object* v___x_2568_; uint8_t v_isShared_2569_; uint8_t v_isSharedCheck_2573_; 
v_a_2566_ = lean_ctor_get(v___x_2565_, 0);
v_isSharedCheck_2573_ = !lean_is_exclusive(v___x_2565_);
if (v_isSharedCheck_2573_ == 0)
{
v___x_2568_ = v___x_2565_;
v_isShared_2569_ = v_isSharedCheck_2573_;
goto v_resetjp_2567_;
}
else
{
lean_inc(v_a_2566_);
lean_dec(v___x_2565_);
v___x_2568_ = lean_box(0);
v_isShared_2569_ = v_isSharedCheck_2573_;
goto v_resetjp_2567_;
}
v_resetjp_2567_:
{
lean_object* v___x_2571_; 
if (v_isShared_2569_ == 0)
{
lean_ctor_set_tag(v___x_2568_, 1);
v___x_2571_ = v___x_2568_;
goto v_reusejp_2570_;
}
else
{
lean_object* v_reuseFailAlloc_2572_; 
v_reuseFailAlloc_2572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2572_, 0, v_a_2566_);
v___x_2571_ = v_reuseFailAlloc_2572_;
goto v_reusejp_2570_;
}
v_reusejp_2570_:
{
v___y_2457_ = v___y_2522_;
v___y_2458_ = v___x_2564_;
v___y_2459_ = v___y_2524_;
v___y_2460_ = v___y_2525_;
v___y_2461_ = v___y_2526_;
v___y_2462_ = v___y_2527_;
v___y_2463_ = v_a_2543_;
v___y_2464_ = v___y_2528_;
v___y_2465_ = v___y_2529_;
v___y_2466_ = v___y_2530_;
v___y_2467_ = v___y_2532_;
v___y_2468_ = v___y_2531_;
v___y_2469_ = v___y_2533_;
v___y_2470_ = v___y_2534_;
v___y_2471_ = v___y_2535_;
v___y_2472_ = v___y_2537_;
v___y_2473_ = v___y_2536_;
v___y_2474_ = v___y_2539_;
v___y_2475_ = v___y_2538_;
v___y_2476_ = v___y_2540_;
v___y_2477_ = v___y_2541_;
v_a_2478_ = v___x_2571_;
goto v___jp_2456_;
}
}
}
else
{
lean_object* v_a_2574_; lean_object* v___x_2576_; uint8_t v_isShared_2577_; uint8_t v_isSharedCheck_2581_; 
v_a_2574_ = lean_ctor_get(v___x_2565_, 0);
v_isSharedCheck_2581_ = !lean_is_exclusive(v___x_2565_);
if (v_isSharedCheck_2581_ == 0)
{
v___x_2576_ = v___x_2565_;
v_isShared_2577_ = v_isSharedCheck_2581_;
goto v_resetjp_2575_;
}
else
{
lean_inc(v_a_2574_);
lean_dec(v___x_2565_);
v___x_2576_ = lean_box(0);
v_isShared_2577_ = v_isSharedCheck_2581_;
goto v_resetjp_2575_;
}
v_resetjp_2575_:
{
lean_object* v___x_2579_; 
if (v_isShared_2577_ == 0)
{
lean_ctor_set_tag(v___x_2576_, 0);
v___x_2579_ = v___x_2576_;
goto v_reusejp_2578_;
}
else
{
lean_object* v_reuseFailAlloc_2580_; 
v_reuseFailAlloc_2580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2580_, 0, v_a_2574_);
v___x_2579_ = v_reuseFailAlloc_2580_;
goto v_reusejp_2578_;
}
v_reusejp_2578_:
{
v___y_2457_ = v___y_2522_;
v___y_2458_ = v___x_2564_;
v___y_2459_ = v___y_2524_;
v___y_2460_ = v___y_2525_;
v___y_2461_ = v___y_2526_;
v___y_2462_ = v___y_2527_;
v___y_2463_ = v_a_2543_;
v___y_2464_ = v___y_2528_;
v___y_2465_ = v___y_2529_;
v___y_2466_ = v___y_2530_;
v___y_2467_ = v___y_2532_;
v___y_2468_ = v___y_2531_;
v___y_2469_ = v___y_2533_;
v___y_2470_ = v___y_2534_;
v___y_2471_ = v___y_2535_;
v___y_2472_ = v___y_2537_;
v___y_2473_ = v___y_2536_;
v___y_2474_ = v___y_2539_;
v___y_2475_ = v___y_2538_;
v___y_2476_ = v___y_2540_;
v___y_2477_ = v___y_2541_;
v_a_2478_ = v___x_2579_;
goto v___jp_2456_;
}
}
}
}
}
v___jp_2582_:
{
if (v_enums_2585_ == 0)
{
v___y_2399_ = v___y_2583_;
v_fixedInt_2400_ = v_fixedInt_2584_;
v___y_2401_ = v___y_2586_;
v___y_2402_ = v___y_2587_;
v___y_2403_ = v___y_2588_;
v___y_2404_ = v___y_2589_;
v___y_2405_ = v___y_2590_;
v___y_2406_ = v___y_2591_;
v___y_2407_ = v___y_2592_;
v___y_2408_ = v___y_2593_;
v___y_2409_ = v___y_2594_;
v___y_2410_ = v___y_2595_;
v___y_2411_ = v___y_2596_;
v___y_2412_ = v___y_2597_;
goto v___jp_2398_;
}
else
{
lean_object* v___x_2598_; lean_object* v_toCold_2599_; lean_object* v_options_2600_; uint8_t v_hasTrace_2601_; 
v___x_2598_ = l_Lean_Meta_Tactic_BVDecide_Normalize_enumsPass;
v_toCold_2599_ = lean_ctor_get(v___y_2596_, 0);
v_options_2600_ = lean_ctor_get(v_toCold_2599_, 2);
v_hasTrace_2601_ = lean_ctor_get_uint8(v_options_2600_, sizeof(void*)*1);
if (v_hasTrace_2601_ == 0)
{
lean_object* v_run_x27_2602_; lean_object* v___x_2603_; 
v_run_x27_2602_ = lean_ctor_get(v___x_2598_, 1);
lean_inc_ref(v_run_x27_2602_);
lean_inc(v___y_2597_);
lean_inc_ref(v___y_2596_);
lean_inc(v___y_2595_);
lean_inc_ref(v___y_2594_);
lean_inc(v___y_2593_);
lean_inc_ref(v___y_2592_);
lean_inc(v___y_2591_);
lean_inc_ref(v___y_2590_);
lean_inc(v___y_2589_);
lean_inc(v___y_2588_);
lean_inc_ref(v___y_2587_);
v___x_2603_ = lean_apply_12(v_run_x27_2602_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_, v___y_2593_, v___y_2594_, v___y_2595_, v___y_2596_, v___y_2597_, lean_box(0));
v___y_2431_ = v___y_2588_;
v___y_2432_ = v___y_2596_;
v___y_2433_ = v___y_2583_;
v___y_2434_ = v___y_2597_;
v___y_2435_ = v___y_2593_;
v___y_2436_ = v___y_2595_;
v___y_2437_ = v___y_2591_;
v___y_2438_ = v___y_2590_;
v___y_2439_ = v___y_2594_;
v___y_2440_ = v___y_2587_;
v___y_2441_ = v___y_2586_;
v___y_2442_ = v___y_2592_;
v___y_2443_ = v___y_2589_;
v___y_2444_ = v___x_2603_;
goto v___jp_2430_;
}
else
{
lean_object* v_name_2604_; lean_object* v_run_x27_2605_; lean_object* v_inheritedTraceOptions_2606_; lean_object* v___f_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; uint8_t v___x_2611_; 
v_name_2604_ = lean_ctor_get(v___x_2598_, 0);
v_run_x27_2605_ = lean_ctor_get(v___x_2598_, 1);
v_inheritedTraceOptions_2606_ = lean_ctor_get(v_toCold_2599_, 11);
lean_inc(v_name_2604_);
v___f_2607_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2607_, 0, v_name_2604_);
v___x_2608_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2609_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_2610_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2611_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2606_, v_options_2600_, v___x_2610_);
if (v___x_2611_ == 0)
{
lean_object* v___x_2612_; uint8_t v___x_2613_; 
v___x_2612_ = l_Lean_trace_profiler;
v___x_2613_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2600_, v___x_2612_);
if (v___x_2613_ == 0)
{
lean_object* v___x_2614_; 
lean_dec_ref(v___f_2607_);
lean_inc_ref(v_run_x27_2605_);
lean_inc(v___y_2597_);
lean_inc_ref(v___y_2596_);
lean_inc(v___y_2595_);
lean_inc_ref(v___y_2594_);
lean_inc(v___y_2593_);
lean_inc_ref(v___y_2592_);
lean_inc(v___y_2591_);
lean_inc_ref(v___y_2590_);
lean_inc(v___y_2589_);
lean_inc(v___y_2588_);
lean_inc_ref(v___y_2587_);
v___x_2614_ = lean_apply_12(v_run_x27_2605_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_, v___y_2593_, v___y_2594_, v___y_2595_, v___y_2596_, v___y_2597_, lean_box(0));
v___y_2431_ = v___y_2588_;
v___y_2432_ = v___y_2596_;
v___y_2433_ = v___y_2583_;
v___y_2434_ = v___y_2597_;
v___y_2435_ = v___y_2593_;
v___y_2436_ = v___y_2595_;
v___y_2437_ = v___y_2591_;
v___y_2438_ = v___y_2590_;
v___y_2439_ = v___y_2594_;
v___y_2440_ = v___y_2587_;
v___y_2441_ = v___y_2586_;
v___y_2442_ = v___y_2592_;
v___y_2443_ = v___y_2589_;
v___y_2444_ = v___x_2614_;
goto v___jp_2430_;
}
else
{
lean_inc_ref(v_run_x27_2605_);
v___y_2522_ = v___x_2609_;
v___y_2523_ = v_run_x27_2605_;
v___y_2524_ = v___f_2607_;
v___y_2525_ = v___y_2588_;
v___y_2526_ = v___x_2611_;
v___y_2527_ = v___y_2596_;
v___y_2528_ = v___y_2583_;
v___y_2529_ = v___y_2597_;
v___y_2530_ = v___x_2608_;
v___y_2531_ = v_options_2600_;
v___y_2532_ = v_hasTrace_2601_;
v___y_2533_ = v___y_2593_;
v___y_2534_ = v___y_2595_;
v___y_2535_ = v___y_2591_;
v___y_2536_ = v___y_2590_;
v___y_2537_ = v___y_2594_;
v___y_2538_ = v___y_2587_;
v___y_2539_ = v___y_2586_;
v___y_2540_ = v___y_2592_;
v___y_2541_ = v___y_2589_;
goto v___jp_2521_;
}
}
else
{
lean_inc_ref(v_run_x27_2605_);
v___y_2522_ = v___x_2609_;
v___y_2523_ = v_run_x27_2605_;
v___y_2524_ = v___f_2607_;
v___y_2525_ = v___y_2588_;
v___y_2526_ = v___x_2611_;
v___y_2527_ = v___y_2596_;
v___y_2528_ = v___y_2583_;
v___y_2529_ = v___y_2597_;
v___y_2530_ = v___x_2608_;
v___y_2531_ = v_options_2600_;
v___y_2532_ = v_hasTrace_2601_;
v___y_2533_ = v___y_2593_;
v___y_2534_ = v___y_2595_;
v___y_2535_ = v___y_2591_;
v___y_2536_ = v___y_2590_;
v___y_2537_ = v___y_2594_;
v___y_2538_ = v___y_2587_;
v___y_2539_ = v___y_2586_;
v___y_2540_ = v___y_2592_;
v___y_2541_ = v___y_2589_;
goto v___jp_2521_;
}
}
}
}
v___jp_2615_:
{
if (lean_obj_tag(v___y_2629_) == 0)
{
lean_object* v_a_2630_; lean_object* v___x_2632_; uint8_t v_isShared_2633_; uint8_t v_isSharedCheck_2641_; 
v_a_2630_ = lean_ctor_get(v___y_2629_, 0);
v_isSharedCheck_2641_ = !lean_is_exclusive(v___y_2629_);
if (v_isSharedCheck_2641_ == 0)
{
v___x_2632_ = v___y_2629_;
v_isShared_2633_ = v_isSharedCheck_2641_;
goto v_resetjp_2631_;
}
else
{
lean_inc(v_a_2630_);
lean_dec(v___y_2629_);
v___x_2632_ = lean_box(0);
v_isShared_2633_ = v_isSharedCheck_2641_;
goto v_resetjp_2631_;
}
v_resetjp_2631_:
{
uint8_t v___x_2634_; 
v___x_2634_ = lean_unbox(v_a_2630_);
lean_dec(v_a_2630_);
if (v___x_2634_ == 0)
{
uint8_t v_fixedInt_2635_; uint8_t v_enums_2636_; 
lean_del_object(v___x_2632_);
v_fixedInt_2635_ = lean_ctor_get_uint8(v___y_2621_, sizeof(void*)*3 + 6);
v_enums_2636_ = lean_ctor_get_uint8(v___y_2621_, sizeof(void*)*3 + 7);
v___y_2583_ = v___y_2621_;
v_fixedInt_2584_ = v_fixedInt_2635_;
v_enums_2585_ = v_enums_2636_;
v___y_2586_ = v___y_2628_;
v___y_2587_ = v___y_2627_;
v___y_2588_ = v___y_2622_;
v___y_2589_ = v___y_2618_;
v___y_2590_ = v___y_2619_;
v___y_2591_ = v___y_2625_;
v___y_2592_ = v___y_2620_;
v___y_2593_ = v___y_2623_;
v___y_2594_ = v___y_2626_;
v___y_2595_ = v___y_2624_;
v___y_2596_ = v___y_2616_;
v___y_2597_ = v___y_2617_;
goto v___jp_2582_;
}
else
{
lean_object* v___x_2637_; lean_object* v___x_2639_; 
v___x_2637_ = lean_box(v___y_2628_);
if (v_isShared_2633_ == 0)
{
lean_ctor_set(v___x_2632_, 0, v___x_2637_);
v___x_2639_ = v___x_2632_;
goto v_reusejp_2638_;
}
else
{
lean_object* v_reuseFailAlloc_2640_; 
v_reuseFailAlloc_2640_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2640_, 0, v___x_2637_);
v___x_2639_ = v_reuseFailAlloc_2640_;
goto v_reusejp_2638_;
}
v_reusejp_2638_:
{
return v___x_2639_;
}
}
}
}
else
{
return v___y_2629_;
}
}
v___jp_2642_:
{
lean_object* v___x_2665_; double v___x_2666_; double v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; 
v___x_2665_ = lean_io_get_num_heartbeats();
v___x_2666_ = lean_float_of_nat(v___y_2657_);
lean_dec(v___y_2657_);
v___x_2667_ = lean_float_of_nat(v___x_2665_);
lean_dec(v___x_2665_);
v___x_2668_ = lean_box_float(v___x_2666_);
v___x_2669_ = lean_box_float(v___x_2667_);
v___x_2670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2670_, 0, v___x_2668_);
lean_ctor_set(v___x_2670_, 1, v___x_2669_);
v___x_2671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2671_, 0, v_a_2664_);
lean_ctor_set(v___x_2671_, 1, v___x_2670_);
lean_inc_ref(v___y_2661_);
lean_inc(v___y_2646_);
v___x_2672_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2646_, v___y_2653_, v___y_2661_, v___y_2643_, v___y_2647_, v___y_2651_, v___y_2656_, v___x_2671_, v___y_2662_, v___y_2654_, v___y_2648_, v___y_2649_, v___y_2659_, v___y_2650_, v___y_2655_, v___y_2660_, v___y_2658_, v___y_2645_, v___y_2644_);
v___y_2616_ = v___y_2645_;
v___y_2617_ = v___y_2644_;
v___y_2618_ = v___y_2648_;
v___y_2619_ = v___y_2649_;
v___y_2620_ = v___y_2650_;
v___y_2621_ = v___y_2652_;
v___y_2622_ = v___y_2654_;
v___y_2623_ = v___y_2655_;
v___y_2624_ = v___y_2658_;
v___y_2625_ = v___y_2659_;
v___y_2626_ = v___y_2660_;
v___y_2627_ = v___y_2662_;
v___y_2628_ = v___y_2663_;
v___y_2629_ = v___x_2672_;
goto v___jp_2615_;
}
v___jp_2673_:
{
lean_object* v___x_2696_; double v___x_2697_; double v___x_2698_; double v___x_2699_; double v___x_2700_; double v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; 
v___x_2696_ = lean_io_mono_nanos_now();
v___x_2697_ = lean_float_of_nat(v___y_2691_);
lean_dec(v___y_2691_);
v___x_2698_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_2699_ = lean_float_div(v___x_2697_, v___x_2698_);
v___x_2700_ = lean_float_of_nat(v___x_2696_);
lean_dec(v___x_2696_);
v___x_2701_ = lean_float_div(v___x_2700_, v___x_2698_);
v___x_2702_ = lean_box_float(v___x_2699_);
v___x_2703_ = lean_box_float(v___x_2701_);
v___x_2704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2704_, 0, v___x_2702_);
lean_ctor_set(v___x_2704_, 1, v___x_2703_);
v___x_2705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2705_, 0, v_a_2695_);
lean_ctor_set(v___x_2705_, 1, v___x_2704_);
lean_inc_ref(v___y_2692_);
lean_inc(v___y_2677_);
v___x_2706_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2677_, v___y_2684_, v___y_2692_, v___y_2674_, v___y_2678_, v___y_2682_, v___y_2687_, v___x_2705_, v___y_2693_, v___y_2685_, v___y_2679_, v___y_2680_, v___y_2689_, v___y_2681_, v___y_2686_, v___y_2690_, v___y_2688_, v___y_2676_, v___y_2675_);
v___y_2616_ = v___y_2676_;
v___y_2617_ = v___y_2675_;
v___y_2618_ = v___y_2679_;
v___y_2619_ = v___y_2680_;
v___y_2620_ = v___y_2681_;
v___y_2621_ = v___y_2683_;
v___y_2622_ = v___y_2685_;
v___y_2623_ = v___y_2686_;
v___y_2624_ = v___y_2688_;
v___y_2625_ = v___y_2689_;
v___y_2626_ = v___y_2690_;
v___y_2627_ = v___y_2693_;
v___y_2628_ = v___y_2694_;
v___y_2629_ = v___x_2706_;
goto v___jp_2615_;
}
v___jp_2707_:
{
lean_object* v___x_2728_; lean_object* v_a_2729_; lean_object* v___x_2730_; uint8_t v___x_2731_; 
v___x_2728_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2709_);
v_a_2729_ = lean_ctor_get(v___x_2728_, 0);
lean_inc(v_a_2729_);
lean_dec_ref(v___x_2728_);
v___x_2730_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2731_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2708_, v___x_2730_);
if (v___x_2731_ == 0)
{
lean_object* v___x_2732_; lean_object* v___x_2733_; 
v___x_2732_ = lean_io_mono_nanos_now();
lean_inc(v___y_2709_);
lean_inc_ref(v___y_2710_);
lean_inc(v___y_2722_);
lean_inc_ref(v___y_2724_);
lean_inc(v___y_2720_);
lean_inc_ref(v___y_2716_);
lean_inc(v___y_2723_);
lean_inc_ref(v___y_2715_);
lean_inc(v___y_2714_);
lean_inc(v___y_2719_);
lean_inc_ref(v___y_2725_);
v___x_2733_ = lean_apply_12(v___y_2712_, v___y_2725_, v___y_2719_, v___y_2714_, v___y_2715_, v___y_2723_, v___y_2716_, v___y_2720_, v___y_2724_, v___y_2722_, v___y_2710_, v___y_2709_, lean_box(0));
if (lean_obj_tag(v___x_2733_) == 0)
{
lean_object* v_a_2734_; lean_object* v___x_2736_; uint8_t v_isShared_2737_; uint8_t v_isSharedCheck_2741_; 
v_a_2734_ = lean_ctor_get(v___x_2733_, 0);
v_isSharedCheck_2741_ = !lean_is_exclusive(v___x_2733_);
if (v_isSharedCheck_2741_ == 0)
{
v___x_2736_ = v___x_2733_;
v_isShared_2737_ = v_isSharedCheck_2741_;
goto v_resetjp_2735_;
}
else
{
lean_inc(v_a_2734_);
lean_dec(v___x_2733_);
v___x_2736_ = lean_box(0);
v_isShared_2737_ = v_isSharedCheck_2741_;
goto v_resetjp_2735_;
}
v_resetjp_2735_:
{
lean_object* v___x_2739_; 
if (v_isShared_2737_ == 0)
{
lean_ctor_set_tag(v___x_2736_, 1);
v___x_2739_ = v___x_2736_;
goto v_reusejp_2738_;
}
else
{
lean_object* v_reuseFailAlloc_2740_; 
v_reuseFailAlloc_2740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2740_, 0, v_a_2734_);
v___x_2739_ = v_reuseFailAlloc_2740_;
goto v_reusejp_2738_;
}
v_reusejp_2738_:
{
v___y_2674_ = v___y_2708_;
v___y_2675_ = v___y_2709_;
v___y_2676_ = v___y_2710_;
v___y_2677_ = v___y_2711_;
v___y_2678_ = v___y_2713_;
v___y_2679_ = v___y_2714_;
v___y_2680_ = v___y_2715_;
v___y_2681_ = v___y_2716_;
v___y_2682_ = v_a_2729_;
v___y_2683_ = v___y_2717_;
v___y_2684_ = v___y_2718_;
v___y_2685_ = v___y_2719_;
v___y_2686_ = v___y_2720_;
v___y_2687_ = v___y_2721_;
v___y_2688_ = v___y_2722_;
v___y_2689_ = v___y_2723_;
v___y_2690_ = v___y_2724_;
v___y_2691_ = v___x_2732_;
v___y_2692_ = v___y_2726_;
v___y_2693_ = v___y_2725_;
v___y_2694_ = v___y_2727_;
v_a_2695_ = v___x_2739_;
goto v___jp_2673_;
}
}
}
else
{
lean_object* v_a_2742_; lean_object* v___x_2744_; uint8_t v_isShared_2745_; uint8_t v_isSharedCheck_2749_; 
v_a_2742_ = lean_ctor_get(v___x_2733_, 0);
v_isSharedCheck_2749_ = !lean_is_exclusive(v___x_2733_);
if (v_isSharedCheck_2749_ == 0)
{
v___x_2744_ = v___x_2733_;
v_isShared_2745_ = v_isSharedCheck_2749_;
goto v_resetjp_2743_;
}
else
{
lean_inc(v_a_2742_);
lean_dec(v___x_2733_);
v___x_2744_ = lean_box(0);
v_isShared_2745_ = v_isSharedCheck_2749_;
goto v_resetjp_2743_;
}
v_resetjp_2743_:
{
lean_object* v___x_2747_; 
if (v_isShared_2745_ == 0)
{
lean_ctor_set_tag(v___x_2744_, 0);
v___x_2747_ = v___x_2744_;
goto v_reusejp_2746_;
}
else
{
lean_object* v_reuseFailAlloc_2748_; 
v_reuseFailAlloc_2748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2748_, 0, v_a_2742_);
v___x_2747_ = v_reuseFailAlloc_2748_;
goto v_reusejp_2746_;
}
v_reusejp_2746_:
{
v___y_2674_ = v___y_2708_;
v___y_2675_ = v___y_2709_;
v___y_2676_ = v___y_2710_;
v___y_2677_ = v___y_2711_;
v___y_2678_ = v___y_2713_;
v___y_2679_ = v___y_2714_;
v___y_2680_ = v___y_2715_;
v___y_2681_ = v___y_2716_;
v___y_2682_ = v_a_2729_;
v___y_2683_ = v___y_2717_;
v___y_2684_ = v___y_2718_;
v___y_2685_ = v___y_2719_;
v___y_2686_ = v___y_2720_;
v___y_2687_ = v___y_2721_;
v___y_2688_ = v___y_2722_;
v___y_2689_ = v___y_2723_;
v___y_2690_ = v___y_2724_;
v___y_2691_ = v___x_2732_;
v___y_2692_ = v___y_2726_;
v___y_2693_ = v___y_2725_;
v___y_2694_ = v___y_2727_;
v_a_2695_ = v___x_2747_;
goto v___jp_2673_;
}
}
}
}
else
{
lean_object* v___x_2750_; lean_object* v___x_2751_; 
v___x_2750_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2709_);
lean_inc_ref(v___y_2710_);
lean_inc(v___y_2722_);
lean_inc_ref(v___y_2724_);
lean_inc(v___y_2720_);
lean_inc_ref(v___y_2716_);
lean_inc(v___y_2723_);
lean_inc_ref(v___y_2715_);
lean_inc(v___y_2714_);
lean_inc(v___y_2719_);
lean_inc_ref(v___y_2725_);
v___x_2751_ = lean_apply_12(v___y_2712_, v___y_2725_, v___y_2719_, v___y_2714_, v___y_2715_, v___y_2723_, v___y_2716_, v___y_2720_, v___y_2724_, v___y_2722_, v___y_2710_, v___y_2709_, lean_box(0));
if (lean_obj_tag(v___x_2751_) == 0)
{
lean_object* v_a_2752_; lean_object* v___x_2754_; uint8_t v_isShared_2755_; uint8_t v_isSharedCheck_2759_; 
v_a_2752_ = lean_ctor_get(v___x_2751_, 0);
v_isSharedCheck_2759_ = !lean_is_exclusive(v___x_2751_);
if (v_isSharedCheck_2759_ == 0)
{
v___x_2754_ = v___x_2751_;
v_isShared_2755_ = v_isSharedCheck_2759_;
goto v_resetjp_2753_;
}
else
{
lean_inc(v_a_2752_);
lean_dec(v___x_2751_);
v___x_2754_ = lean_box(0);
v_isShared_2755_ = v_isSharedCheck_2759_;
goto v_resetjp_2753_;
}
v_resetjp_2753_:
{
lean_object* v___x_2757_; 
if (v_isShared_2755_ == 0)
{
lean_ctor_set_tag(v___x_2754_, 1);
v___x_2757_ = v___x_2754_;
goto v_reusejp_2756_;
}
else
{
lean_object* v_reuseFailAlloc_2758_; 
v_reuseFailAlloc_2758_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2758_, 0, v_a_2752_);
v___x_2757_ = v_reuseFailAlloc_2758_;
goto v_reusejp_2756_;
}
v_reusejp_2756_:
{
v___y_2643_ = v___y_2708_;
v___y_2644_ = v___y_2709_;
v___y_2645_ = v___y_2710_;
v___y_2646_ = v___y_2711_;
v___y_2647_ = v___y_2713_;
v___y_2648_ = v___y_2714_;
v___y_2649_ = v___y_2715_;
v___y_2650_ = v___y_2716_;
v___y_2651_ = v_a_2729_;
v___y_2652_ = v___y_2717_;
v___y_2653_ = v___y_2718_;
v___y_2654_ = v___y_2719_;
v___y_2655_ = v___y_2720_;
v___y_2656_ = v___y_2721_;
v___y_2657_ = v___x_2750_;
v___y_2658_ = v___y_2722_;
v___y_2659_ = v___y_2723_;
v___y_2660_ = v___y_2724_;
v___y_2661_ = v___y_2726_;
v___y_2662_ = v___y_2725_;
v___y_2663_ = v___y_2727_;
v_a_2664_ = v___x_2757_;
goto v___jp_2642_;
}
}
}
else
{
lean_object* v_a_2760_; lean_object* v___x_2762_; uint8_t v_isShared_2763_; uint8_t v_isSharedCheck_2767_; 
v_a_2760_ = lean_ctor_get(v___x_2751_, 0);
v_isSharedCheck_2767_ = !lean_is_exclusive(v___x_2751_);
if (v_isSharedCheck_2767_ == 0)
{
v___x_2762_ = v___x_2751_;
v_isShared_2763_ = v_isSharedCheck_2767_;
goto v_resetjp_2761_;
}
else
{
lean_inc(v_a_2760_);
lean_dec(v___x_2751_);
v___x_2762_ = lean_box(0);
v_isShared_2763_ = v_isSharedCheck_2767_;
goto v_resetjp_2761_;
}
v_resetjp_2761_:
{
lean_object* v___x_2765_; 
if (v_isShared_2763_ == 0)
{
lean_ctor_set_tag(v___x_2762_, 0);
v___x_2765_ = v___x_2762_;
goto v_reusejp_2764_;
}
else
{
lean_object* v_reuseFailAlloc_2766_; 
v_reuseFailAlloc_2766_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2766_, 0, v_a_2760_);
v___x_2765_ = v_reuseFailAlloc_2766_;
goto v_reusejp_2764_;
}
v_reusejp_2764_:
{
v___y_2643_ = v___y_2708_;
v___y_2644_ = v___y_2709_;
v___y_2645_ = v___y_2710_;
v___y_2646_ = v___y_2711_;
v___y_2647_ = v___y_2713_;
v___y_2648_ = v___y_2714_;
v___y_2649_ = v___y_2715_;
v___y_2650_ = v___y_2716_;
v___y_2651_ = v_a_2729_;
v___y_2652_ = v___y_2717_;
v___y_2653_ = v___y_2718_;
v___y_2654_ = v___y_2719_;
v___y_2655_ = v___y_2720_;
v___y_2656_ = v___y_2721_;
v___y_2657_ = v___x_2750_;
v___y_2658_ = v___y_2722_;
v___y_2659_ = v___y_2723_;
v___y_2660_ = v___y_2724_;
v___y_2661_ = v___y_2726_;
v___y_2662_ = v___y_2725_;
v___y_2663_ = v___y_2727_;
v_a_2664_ = v___x_2765_;
goto v___jp_2642_;
}
}
}
}
}
v___jp_2768_:
{
if (v_structures_2770_ == 0)
{
v___y_2583_ = v___y_2769_;
v_fixedInt_2584_ = v_fixedInt_2771_;
v_enums_2585_ = v_enums_2772_;
v___y_2586_ = v___y_2773_;
v___y_2587_ = v___y_2774_;
v___y_2588_ = v___y_2775_;
v___y_2589_ = v___y_2776_;
v___y_2590_ = v___y_2777_;
v___y_2591_ = v___y_2778_;
v___y_2592_ = v___y_2779_;
v___y_2593_ = v___y_2780_;
v___y_2594_ = v___y_2781_;
v___y_2595_ = v___y_2782_;
v___y_2596_ = v___y_2783_;
v___y_2597_ = v___y_2784_;
goto v___jp_2582_;
}
else
{
lean_object* v___x_2785_; lean_object* v_toCold_2786_; lean_object* v_options_2787_; uint8_t v_hasTrace_2788_; 
v___x_2785_ = l_Lean_Meta_Tactic_BVDecide_Normalize_structuresPass;
v_toCold_2786_ = lean_ctor_get(v___y_2783_, 0);
v_options_2787_ = lean_ctor_get(v_toCold_2786_, 2);
v_hasTrace_2788_ = lean_ctor_get_uint8(v_options_2787_, sizeof(void*)*1);
if (v_hasTrace_2788_ == 0)
{
lean_object* v_run_x27_2789_; lean_object* v___x_2790_; 
v_run_x27_2789_ = lean_ctor_get(v___x_2785_, 1);
lean_inc_ref(v_run_x27_2789_);
lean_inc(v___y_2784_);
lean_inc_ref(v___y_2783_);
lean_inc(v___y_2782_);
lean_inc_ref(v___y_2781_);
lean_inc(v___y_2780_);
lean_inc_ref(v___y_2779_);
lean_inc(v___y_2778_);
lean_inc_ref(v___y_2777_);
lean_inc(v___y_2776_);
lean_inc(v___y_2775_);
lean_inc_ref(v___y_2774_);
v___x_2790_ = lean_apply_12(v_run_x27_2789_, v___y_2774_, v___y_2775_, v___y_2776_, v___y_2777_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_, lean_box(0));
v___y_2616_ = v___y_2783_;
v___y_2617_ = v___y_2784_;
v___y_2618_ = v___y_2776_;
v___y_2619_ = v___y_2777_;
v___y_2620_ = v___y_2779_;
v___y_2621_ = v___y_2769_;
v___y_2622_ = v___y_2775_;
v___y_2623_ = v___y_2780_;
v___y_2624_ = v___y_2782_;
v___y_2625_ = v___y_2778_;
v___y_2626_ = v___y_2781_;
v___y_2627_ = v___y_2774_;
v___y_2628_ = v___y_2773_;
v___y_2629_ = v___x_2790_;
goto v___jp_2615_;
}
else
{
lean_object* v_name_2791_; lean_object* v_run_x27_2792_; lean_object* v_inheritedTraceOptions_2793_; lean_object* v___f_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; uint8_t v___x_2798_; 
v_name_2791_ = lean_ctor_get(v___x_2785_, 0);
v_run_x27_2792_ = lean_ctor_get(v___x_2785_, 1);
v_inheritedTraceOptions_2793_ = lean_ctor_get(v_toCold_2786_, 11);
lean_inc(v_name_2791_);
v___f_2794_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2794_, 0, v_name_2791_);
v___x_2795_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2796_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_2797_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2798_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2793_, v_options_2787_, v___x_2797_);
if (v___x_2798_ == 0)
{
lean_object* v___x_2799_; uint8_t v___x_2800_; 
v___x_2799_ = l_Lean_trace_profiler;
v___x_2800_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2787_, v___x_2799_);
if (v___x_2800_ == 0)
{
lean_object* v___x_2801_; 
lean_dec_ref(v___f_2794_);
lean_inc_ref(v_run_x27_2792_);
lean_inc(v___y_2784_);
lean_inc_ref(v___y_2783_);
lean_inc(v___y_2782_);
lean_inc_ref(v___y_2781_);
lean_inc(v___y_2780_);
lean_inc_ref(v___y_2779_);
lean_inc(v___y_2778_);
lean_inc_ref(v___y_2777_);
lean_inc(v___y_2776_);
lean_inc(v___y_2775_);
lean_inc_ref(v___y_2774_);
v___x_2801_ = lean_apply_12(v_run_x27_2792_, v___y_2774_, v___y_2775_, v___y_2776_, v___y_2777_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_, v___y_2782_, v___y_2783_, v___y_2784_, lean_box(0));
v___y_2616_ = v___y_2783_;
v___y_2617_ = v___y_2784_;
v___y_2618_ = v___y_2776_;
v___y_2619_ = v___y_2777_;
v___y_2620_ = v___y_2779_;
v___y_2621_ = v___y_2769_;
v___y_2622_ = v___y_2775_;
v___y_2623_ = v___y_2780_;
v___y_2624_ = v___y_2782_;
v___y_2625_ = v___y_2778_;
v___y_2626_ = v___y_2781_;
v___y_2627_ = v___y_2774_;
v___y_2628_ = v___y_2773_;
v___y_2629_ = v___x_2801_;
goto v___jp_2615_;
}
else
{
lean_inc_ref(v_run_x27_2792_);
v___y_2708_ = v_options_2787_;
v___y_2709_ = v___y_2784_;
v___y_2710_ = v___y_2783_;
v___y_2711_ = v___x_2795_;
v___y_2712_ = v_run_x27_2792_;
v___y_2713_ = v___x_2798_;
v___y_2714_ = v___y_2776_;
v___y_2715_ = v___y_2777_;
v___y_2716_ = v___y_2779_;
v___y_2717_ = v___y_2769_;
v___y_2718_ = v_hasTrace_2788_;
v___y_2719_ = v___y_2775_;
v___y_2720_ = v___y_2780_;
v___y_2721_ = v___f_2794_;
v___y_2722_ = v___y_2782_;
v___y_2723_ = v___y_2778_;
v___y_2724_ = v___y_2781_;
v___y_2725_ = v___y_2774_;
v___y_2726_ = v___x_2796_;
v___y_2727_ = v___y_2773_;
goto v___jp_2707_;
}
}
else
{
lean_inc_ref(v_run_x27_2792_);
v___y_2708_ = v_options_2787_;
v___y_2709_ = v___y_2784_;
v___y_2710_ = v___y_2783_;
v___y_2711_ = v___x_2795_;
v___y_2712_ = v_run_x27_2792_;
v___y_2713_ = v___x_2798_;
v___y_2714_ = v___y_2776_;
v___y_2715_ = v___y_2777_;
v___y_2716_ = v___y_2779_;
v___y_2717_ = v___y_2769_;
v___y_2718_ = v_hasTrace_2788_;
v___y_2719_ = v___y_2775_;
v___y_2720_ = v___y_2780_;
v___y_2721_ = v___f_2794_;
v___y_2722_ = v___y_2782_;
v___y_2723_ = v___y_2778_;
v___y_2724_ = v___y_2781_;
v___y_2725_ = v___y_2774_;
v___y_2726_ = v___x_2796_;
v___y_2727_ = v___y_2773_;
goto v___jp_2707_;
}
}
}
}
v___jp_2802_:
{
if (lean_obj_tag(v___y_2816_) == 0)
{
lean_object* v_a_2817_; lean_object* v___x_2819_; uint8_t v_isShared_2820_; uint8_t v_isSharedCheck_2829_; 
v_a_2817_ = lean_ctor_get(v___y_2816_, 0);
v_isSharedCheck_2829_ = !lean_is_exclusive(v___y_2816_);
if (v_isSharedCheck_2829_ == 0)
{
v___x_2819_ = v___y_2816_;
v_isShared_2820_ = v_isSharedCheck_2829_;
goto v_resetjp_2818_;
}
else
{
lean_inc(v_a_2817_);
lean_dec(v___y_2816_);
v___x_2819_ = lean_box(0);
v_isShared_2820_ = v_isSharedCheck_2829_;
goto v_resetjp_2818_;
}
v_resetjp_2818_:
{
uint8_t v___x_2821_; 
v___x_2821_ = lean_unbox(v_a_2817_);
lean_dec(v_a_2817_);
if (v___x_2821_ == 0)
{
uint8_t v_structures_2822_; uint8_t v_fixedInt_2823_; uint8_t v_enums_2824_; 
lean_del_object(v___x_2819_);
v_structures_2822_ = lean_ctor_get_uint8(v___y_2805_, sizeof(void*)*3 + 5);
v_fixedInt_2823_ = lean_ctor_get_uint8(v___y_2805_, sizeof(void*)*3 + 6);
v_enums_2824_ = lean_ctor_get_uint8(v___y_2805_, sizeof(void*)*3 + 7);
v___y_2769_ = v___y_2805_;
v_structures_2770_ = v_structures_2822_;
v_fixedInt_2771_ = v_fixedInt_2823_;
v_enums_2772_ = v_enums_2824_;
v___y_2773_ = v___y_2815_;
v___y_2774_ = v___y_2811_;
v___y_2775_ = v___y_2809_;
v___y_2776_ = v___y_2814_;
v___y_2777_ = v___y_2803_;
v___y_2778_ = v___y_2810_;
v___y_2779_ = v___y_2812_;
v___y_2780_ = v___y_2807_;
v___y_2781_ = v___y_2808_;
v___y_2782_ = v___y_2804_;
v___y_2783_ = v___y_2813_;
v___y_2784_ = v___y_2806_;
goto v___jp_2768_;
}
else
{
lean_object* v___x_2825_; lean_object* v___x_2827_; 
v___x_2825_ = lean_box(v___y_2815_);
if (v_isShared_2820_ == 0)
{
lean_ctor_set(v___x_2819_, 0, v___x_2825_);
v___x_2827_ = v___x_2819_;
goto v_reusejp_2826_;
}
else
{
lean_object* v_reuseFailAlloc_2828_; 
v_reuseFailAlloc_2828_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2828_, 0, v___x_2825_);
v___x_2827_ = v_reuseFailAlloc_2828_;
goto v_reusejp_2826_;
}
v_reusejp_2826_:
{
return v___x_2827_;
}
}
}
}
else
{
return v___y_2816_;
}
}
v___jp_2830_:
{
lean_object* v___x_2853_; double v___x_2854_; double v___x_2855_; double v___x_2856_; double v___x_2857_; double v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; 
v___x_2853_ = lean_io_mono_nanos_now();
v___x_2854_ = lean_float_of_nat(v___y_2839_);
lean_dec(v___y_2839_);
v___x_2855_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_2856_ = lean_float_div(v___x_2854_, v___x_2855_);
v___x_2857_ = lean_float_of_nat(v___x_2853_);
lean_dec(v___x_2853_);
v___x_2858_ = lean_float_div(v___x_2857_, v___x_2855_);
v___x_2859_ = lean_box_float(v___x_2856_);
v___x_2860_ = lean_box_float(v___x_2858_);
v___x_2861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2861_, 0, v___x_2859_);
lean_ctor_set(v___x_2861_, 1, v___x_2860_);
v___x_2862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2862_, 0, v_a_2852_);
lean_ctor_set(v___x_2862_, 1, v___x_2861_);
lean_inc_ref(v___y_2836_);
lean_inc(v___y_2837_);
v___x_2863_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2837_, v___y_2851_, v___y_2836_, v___y_2831_, v___y_2840_, v___y_2842_, v___y_2845_, v___x_2862_, v___y_2846_, v___y_2843_, v___y_2850_, v___y_2832_, v___y_2844_, v___y_2847_, v___y_2838_, v___y_2841_, v___y_2833_, v___y_2848_, v___y_2835_);
v___y_2803_ = v___y_2832_;
v___y_2804_ = v___y_2833_;
v___y_2805_ = v___y_2834_;
v___y_2806_ = v___y_2835_;
v___y_2807_ = v___y_2838_;
v___y_2808_ = v___y_2841_;
v___y_2809_ = v___y_2843_;
v___y_2810_ = v___y_2844_;
v___y_2811_ = v___y_2846_;
v___y_2812_ = v___y_2847_;
v___y_2813_ = v___y_2848_;
v___y_2814_ = v___y_2850_;
v___y_2815_ = v___y_2849_;
v___y_2816_ = v___x_2863_;
goto v___jp_2802_;
}
v___jp_2864_:
{
lean_object* v___x_2887_; double v___x_2888_; double v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; 
v___x_2887_ = lean_io_get_num_heartbeats();
v___x_2888_ = lean_float_of_nat(v___y_2878_);
lean_dec(v___y_2878_);
v___x_2889_ = lean_float_of_nat(v___x_2887_);
lean_dec(v___x_2887_);
v___x_2890_ = lean_box_float(v___x_2888_);
v___x_2891_ = lean_box_float(v___x_2889_);
v___x_2892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2892_, 0, v___x_2890_);
lean_ctor_set(v___x_2892_, 1, v___x_2891_);
v___x_2893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2893_, 0, v_a_2886_);
lean_ctor_set(v___x_2893_, 1, v___x_2892_);
lean_inc_ref(v___y_2870_);
lean_inc(v___y_2871_);
v___x_2894_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2871_, v___y_2885_, v___y_2870_, v___y_2865_, v___y_2873_, v___y_2875_, v___y_2879_, v___x_2893_, v___y_2880_, v___y_2876_, v___y_2884_, v___y_2866_, v___y_2877_, v___y_2881_, v___y_2872_, v___y_2874_, v___y_2867_, v___y_2882_, v___y_2869_);
v___y_2803_ = v___y_2866_;
v___y_2804_ = v___y_2867_;
v___y_2805_ = v___y_2868_;
v___y_2806_ = v___y_2869_;
v___y_2807_ = v___y_2872_;
v___y_2808_ = v___y_2874_;
v___y_2809_ = v___y_2876_;
v___y_2810_ = v___y_2877_;
v___y_2811_ = v___y_2880_;
v___y_2812_ = v___y_2881_;
v___y_2813_ = v___y_2882_;
v___y_2814_ = v___y_2884_;
v___y_2815_ = v___y_2883_;
v___y_2816_ = v___x_2894_;
goto v___jp_2802_;
}
v___jp_2895_:
{
lean_object* v___x_2916_; lean_object* v_a_2917_; lean_object* v___x_2918_; uint8_t v___x_2919_; 
v___x_2916_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2900_);
v_a_2917_ = lean_ctor_get(v___x_2916_, 0);
lean_inc(v_a_2917_);
lean_dec_ref(v___x_2916_);
v___x_2918_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2919_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2896_, v___x_2918_);
if (v___x_2919_ == 0)
{
lean_object* v___x_2920_; lean_object* v___x_2921_; 
v___x_2920_ = lean_io_mono_nanos_now();
lean_inc(v___y_2900_);
lean_inc_ref(v___y_2912_);
lean_inc(v___y_2898_);
lean_inc_ref(v___y_2905_);
lean_inc(v___y_2903_);
lean_inc_ref(v___y_2911_);
lean_inc(v___y_2908_);
lean_inc_ref(v___y_2897_);
lean_inc(v___y_2913_);
lean_inc(v___y_2906_);
lean_inc_ref(v___y_2909_);
v___x_2921_ = lean_apply_12(v___y_2907_, v___y_2909_, v___y_2906_, v___y_2913_, v___y_2897_, v___y_2908_, v___y_2911_, v___y_2903_, v___y_2905_, v___y_2898_, v___y_2912_, v___y_2900_, lean_box(0));
if (lean_obj_tag(v___x_2921_) == 0)
{
lean_object* v_a_2922_; lean_object* v___x_2924_; uint8_t v_isShared_2925_; uint8_t v_isSharedCheck_2929_; 
v_a_2922_ = lean_ctor_get(v___x_2921_, 0);
v_isSharedCheck_2929_ = !lean_is_exclusive(v___x_2921_);
if (v_isSharedCheck_2929_ == 0)
{
v___x_2924_ = v___x_2921_;
v_isShared_2925_ = v_isSharedCheck_2929_;
goto v_resetjp_2923_;
}
else
{
lean_inc(v_a_2922_);
lean_dec(v___x_2921_);
v___x_2924_ = lean_box(0);
v_isShared_2925_ = v_isSharedCheck_2929_;
goto v_resetjp_2923_;
}
v_resetjp_2923_:
{
lean_object* v___x_2927_; 
if (v_isShared_2925_ == 0)
{
lean_ctor_set_tag(v___x_2924_, 1);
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
v___y_2831_ = v___y_2896_;
v___y_2832_ = v___y_2897_;
v___y_2833_ = v___y_2898_;
v___y_2834_ = v___y_2899_;
v___y_2835_ = v___y_2900_;
v___y_2836_ = v___y_2901_;
v___y_2837_ = v___y_2902_;
v___y_2838_ = v___y_2903_;
v___y_2839_ = v___x_2920_;
v___y_2840_ = v___y_2904_;
v___y_2841_ = v___y_2905_;
v___y_2842_ = v_a_2917_;
v___y_2843_ = v___y_2906_;
v___y_2844_ = v___y_2908_;
v___y_2845_ = v___y_2910_;
v___y_2846_ = v___y_2909_;
v___y_2847_ = v___y_2911_;
v___y_2848_ = v___y_2912_;
v___y_2849_ = v___y_2914_;
v___y_2850_ = v___y_2913_;
v___y_2851_ = v___y_2915_;
v_a_2852_ = v___x_2927_;
goto v___jp_2830_;
}
}
}
else
{
lean_object* v_a_2930_; lean_object* v___x_2932_; uint8_t v_isShared_2933_; uint8_t v_isSharedCheck_2937_; 
v_a_2930_ = lean_ctor_get(v___x_2921_, 0);
v_isSharedCheck_2937_ = !lean_is_exclusive(v___x_2921_);
if (v_isSharedCheck_2937_ == 0)
{
v___x_2932_ = v___x_2921_;
v_isShared_2933_ = v_isSharedCheck_2937_;
goto v_resetjp_2931_;
}
else
{
lean_inc(v_a_2930_);
lean_dec(v___x_2921_);
v___x_2932_ = lean_box(0);
v_isShared_2933_ = v_isSharedCheck_2937_;
goto v_resetjp_2931_;
}
v_resetjp_2931_:
{
lean_object* v___x_2935_; 
if (v_isShared_2933_ == 0)
{
lean_ctor_set_tag(v___x_2932_, 0);
v___x_2935_ = v___x_2932_;
goto v_reusejp_2934_;
}
else
{
lean_object* v_reuseFailAlloc_2936_; 
v_reuseFailAlloc_2936_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2936_, 0, v_a_2930_);
v___x_2935_ = v_reuseFailAlloc_2936_;
goto v_reusejp_2934_;
}
v_reusejp_2934_:
{
v___y_2831_ = v___y_2896_;
v___y_2832_ = v___y_2897_;
v___y_2833_ = v___y_2898_;
v___y_2834_ = v___y_2899_;
v___y_2835_ = v___y_2900_;
v___y_2836_ = v___y_2901_;
v___y_2837_ = v___y_2902_;
v___y_2838_ = v___y_2903_;
v___y_2839_ = v___x_2920_;
v___y_2840_ = v___y_2904_;
v___y_2841_ = v___y_2905_;
v___y_2842_ = v_a_2917_;
v___y_2843_ = v___y_2906_;
v___y_2844_ = v___y_2908_;
v___y_2845_ = v___y_2910_;
v___y_2846_ = v___y_2909_;
v___y_2847_ = v___y_2911_;
v___y_2848_ = v___y_2912_;
v___y_2849_ = v___y_2914_;
v___y_2850_ = v___y_2913_;
v___y_2851_ = v___y_2915_;
v_a_2852_ = v___x_2935_;
goto v___jp_2830_;
}
}
}
}
else
{
lean_object* v___x_2938_; lean_object* v___x_2939_; 
v___x_2938_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2900_);
lean_inc_ref(v___y_2912_);
lean_inc(v___y_2898_);
lean_inc_ref(v___y_2905_);
lean_inc(v___y_2903_);
lean_inc_ref(v___y_2911_);
lean_inc(v___y_2908_);
lean_inc_ref(v___y_2897_);
lean_inc(v___y_2913_);
lean_inc(v___y_2906_);
lean_inc_ref(v___y_2909_);
v___x_2939_ = lean_apply_12(v___y_2907_, v___y_2909_, v___y_2906_, v___y_2913_, v___y_2897_, v___y_2908_, v___y_2911_, v___y_2903_, v___y_2905_, v___y_2898_, v___y_2912_, v___y_2900_, lean_box(0));
if (lean_obj_tag(v___x_2939_) == 0)
{
lean_object* v_a_2940_; lean_object* v___x_2942_; uint8_t v_isShared_2943_; uint8_t v_isSharedCheck_2947_; 
v_a_2940_ = lean_ctor_get(v___x_2939_, 0);
v_isSharedCheck_2947_ = !lean_is_exclusive(v___x_2939_);
if (v_isSharedCheck_2947_ == 0)
{
v___x_2942_ = v___x_2939_;
v_isShared_2943_ = v_isSharedCheck_2947_;
goto v_resetjp_2941_;
}
else
{
lean_inc(v_a_2940_);
lean_dec(v___x_2939_);
v___x_2942_ = lean_box(0);
v_isShared_2943_ = v_isSharedCheck_2947_;
goto v_resetjp_2941_;
}
v_resetjp_2941_:
{
lean_object* v___x_2945_; 
if (v_isShared_2943_ == 0)
{
lean_ctor_set_tag(v___x_2942_, 1);
v___x_2945_ = v___x_2942_;
goto v_reusejp_2944_;
}
else
{
lean_object* v_reuseFailAlloc_2946_; 
v_reuseFailAlloc_2946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2946_, 0, v_a_2940_);
v___x_2945_ = v_reuseFailAlloc_2946_;
goto v_reusejp_2944_;
}
v_reusejp_2944_:
{
v___y_2865_ = v___y_2896_;
v___y_2866_ = v___y_2897_;
v___y_2867_ = v___y_2898_;
v___y_2868_ = v___y_2899_;
v___y_2869_ = v___y_2900_;
v___y_2870_ = v___y_2901_;
v___y_2871_ = v___y_2902_;
v___y_2872_ = v___y_2903_;
v___y_2873_ = v___y_2904_;
v___y_2874_ = v___y_2905_;
v___y_2875_ = v_a_2917_;
v___y_2876_ = v___y_2906_;
v___y_2877_ = v___y_2908_;
v___y_2878_ = v___x_2938_;
v___y_2879_ = v___y_2910_;
v___y_2880_ = v___y_2909_;
v___y_2881_ = v___y_2911_;
v___y_2882_ = v___y_2912_;
v___y_2883_ = v___y_2914_;
v___y_2884_ = v___y_2913_;
v___y_2885_ = v___y_2915_;
v_a_2886_ = v___x_2945_;
goto v___jp_2864_;
}
}
}
else
{
lean_object* v_a_2948_; lean_object* v___x_2950_; uint8_t v_isShared_2951_; uint8_t v_isSharedCheck_2955_; 
v_a_2948_ = lean_ctor_get(v___x_2939_, 0);
v_isSharedCheck_2955_ = !lean_is_exclusive(v___x_2939_);
if (v_isSharedCheck_2955_ == 0)
{
v___x_2950_ = v___x_2939_;
v_isShared_2951_ = v_isSharedCheck_2955_;
goto v_resetjp_2949_;
}
else
{
lean_inc(v_a_2948_);
lean_dec(v___x_2939_);
v___x_2950_ = lean_box(0);
v_isShared_2951_ = v_isSharedCheck_2955_;
goto v_resetjp_2949_;
}
v_resetjp_2949_:
{
lean_object* v___x_2953_; 
if (v_isShared_2951_ == 0)
{
lean_ctor_set_tag(v___x_2950_, 0);
v___x_2953_ = v___x_2950_;
goto v_reusejp_2952_;
}
else
{
lean_object* v_reuseFailAlloc_2954_; 
v_reuseFailAlloc_2954_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2954_, 0, v_a_2948_);
v___x_2953_ = v_reuseFailAlloc_2954_;
goto v_reusejp_2952_;
}
v_reusejp_2952_:
{
v___y_2865_ = v___y_2896_;
v___y_2866_ = v___y_2897_;
v___y_2867_ = v___y_2898_;
v___y_2868_ = v___y_2899_;
v___y_2869_ = v___y_2900_;
v___y_2870_ = v___y_2901_;
v___y_2871_ = v___y_2902_;
v___y_2872_ = v___y_2903_;
v___y_2873_ = v___y_2904_;
v___y_2874_ = v___y_2905_;
v___y_2875_ = v_a_2917_;
v___y_2876_ = v___y_2906_;
v___y_2877_ = v___y_2908_;
v___y_2878_ = v___x_2938_;
v___y_2879_ = v___y_2910_;
v___y_2880_ = v___y_2909_;
v___y_2881_ = v___y_2911_;
v___y_2882_ = v___y_2912_;
v___y_2883_ = v___y_2914_;
v___y_2884_ = v___y_2913_;
v___y_2885_ = v___y_2915_;
v_a_2886_ = v___x_2953_;
goto v___jp_2864_;
}
}
}
}
}
v___jp_2956_:
{
if (lean_obj_tag(v___y_2969_) == 0)
{
lean_object* v_a_2970_; lean_object* v___x_2972_; uint8_t v_isShared_2973_; uint8_t v_isSharedCheck_3001_; 
v_a_2970_ = lean_ctor_get(v___y_2969_, 0);
v_isSharedCheck_3001_ = !lean_is_exclusive(v___y_2969_);
if (v_isSharedCheck_3001_ == 0)
{
v___x_2972_ = v___y_2969_;
v_isShared_2973_ = v_isSharedCheck_3001_;
goto v_resetjp_2971_;
}
else
{
lean_inc(v_a_2970_);
lean_dec(v___y_2969_);
v___x_2972_ = lean_box(0);
v_isShared_2973_ = v_isSharedCheck_3001_;
goto v_resetjp_2971_;
}
v_resetjp_2971_:
{
uint8_t v___x_2974_; uint8_t v___x_2975_; 
v___x_2974_ = 1;
v___x_2975_ = lean_unbox(v_a_2970_);
lean_dec(v_a_2970_);
if (v___x_2975_ == 0)
{
uint8_t v_epr_2976_; 
lean_del_object(v___x_2972_);
v_epr_2976_ = lean_ctor_get_uint8(v___y_2964_, sizeof(void*)*3 + 12);
if (v_epr_2976_ == 0)
{
uint8_t v_structures_2977_; uint8_t v_fixedInt_2978_; uint8_t v_enums_2979_; 
v_structures_2977_ = lean_ctor_get_uint8(v___y_2964_, sizeof(void*)*3 + 5);
v_fixedInt_2978_ = lean_ctor_get_uint8(v___y_2964_, sizeof(void*)*3 + 6);
v_enums_2979_ = lean_ctor_get_uint8(v___y_2964_, sizeof(void*)*3 + 7);
v___y_2769_ = v___y_2964_;
v_structures_2770_ = v_structures_2977_;
v_fixedInt_2771_ = v_fixedInt_2978_;
v_enums_2772_ = v_enums_2979_;
v___y_2773_ = v___x_2974_;
v___y_2774_ = v___y_2961_;
v___y_2775_ = v___y_2958_;
v___y_2776_ = v___y_2967_;
v___y_2777_ = v___y_2959_;
v___y_2778_ = v___y_2960_;
v___y_2779_ = v___y_2963_;
v___y_2780_ = v___y_2968_;
v___y_2781_ = v___y_2957_;
v___y_2782_ = v___y_2962_;
v___y_2783_ = v___y_2965_;
v___y_2784_ = v___y_2966_;
goto v___jp_2768_;
}
else
{
lean_object* v___x_2980_; lean_object* v_toCold_2981_; lean_object* v_options_2982_; uint8_t v_hasTrace_2983_; 
v___x_2980_ = l_Lean_Meta_Tactic_BVDecide_EPR_eprDetectPass;
v_toCold_2981_ = lean_ctor_get(v___y_2965_, 0);
v_options_2982_ = lean_ctor_get(v_toCold_2981_, 2);
v_hasTrace_2983_ = lean_ctor_get_uint8(v_options_2982_, sizeof(void*)*1);
if (v_hasTrace_2983_ == 0)
{
lean_object* v_run_x27_2984_; lean_object* v___x_2985_; 
v_run_x27_2984_ = lean_ctor_get(v___x_2980_, 1);
lean_inc_ref(v_run_x27_2984_);
lean_inc(v___y_2966_);
lean_inc_ref(v___y_2965_);
lean_inc(v___y_2962_);
lean_inc_ref(v___y_2957_);
lean_inc(v___y_2968_);
lean_inc_ref(v___y_2963_);
lean_inc(v___y_2960_);
lean_inc_ref(v___y_2959_);
lean_inc(v___y_2967_);
lean_inc(v___y_2958_);
lean_inc_ref(v___y_2961_);
v___x_2985_ = lean_apply_12(v_run_x27_2984_, v___y_2961_, v___y_2958_, v___y_2967_, v___y_2959_, v___y_2960_, v___y_2963_, v___y_2968_, v___y_2957_, v___y_2962_, v___y_2965_, v___y_2966_, lean_box(0));
v___y_2803_ = v___y_2959_;
v___y_2804_ = v___y_2962_;
v___y_2805_ = v___y_2964_;
v___y_2806_ = v___y_2966_;
v___y_2807_ = v___y_2968_;
v___y_2808_ = v___y_2957_;
v___y_2809_ = v___y_2958_;
v___y_2810_ = v___y_2960_;
v___y_2811_ = v___y_2961_;
v___y_2812_ = v___y_2963_;
v___y_2813_ = v___y_2965_;
v___y_2814_ = v___y_2967_;
v___y_2815_ = v___x_2974_;
v___y_2816_ = v___x_2985_;
goto v___jp_2802_;
}
else
{
lean_object* v_name_2986_; lean_object* v_run_x27_2987_; lean_object* v_inheritedTraceOptions_2988_; lean_object* v___f_2989_; lean_object* v___x_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; uint8_t v___x_2993_; 
v_name_2986_ = lean_ctor_get(v___x_2980_, 0);
v_run_x27_2987_ = lean_ctor_get(v___x_2980_, 1);
v_inheritedTraceOptions_2988_ = lean_ctor_get(v_toCold_2981_, 11);
lean_inc(v_name_2986_);
v___f_2989_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2989_, 0, v_name_2986_);
v___x_2990_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2991_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_2992_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2993_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2988_, v_options_2982_, v___x_2992_);
if (v___x_2993_ == 0)
{
lean_object* v___x_2994_; uint8_t v___x_2995_; 
v___x_2994_ = l_Lean_trace_profiler;
v___x_2995_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2982_, v___x_2994_);
if (v___x_2995_ == 0)
{
lean_object* v___x_2996_; 
lean_dec_ref(v___f_2989_);
lean_inc_ref(v_run_x27_2987_);
lean_inc(v___y_2966_);
lean_inc_ref(v___y_2965_);
lean_inc(v___y_2962_);
lean_inc_ref(v___y_2957_);
lean_inc(v___y_2968_);
lean_inc_ref(v___y_2963_);
lean_inc(v___y_2960_);
lean_inc_ref(v___y_2959_);
lean_inc(v___y_2967_);
lean_inc(v___y_2958_);
lean_inc_ref(v___y_2961_);
v___x_2996_ = lean_apply_12(v_run_x27_2987_, v___y_2961_, v___y_2958_, v___y_2967_, v___y_2959_, v___y_2960_, v___y_2963_, v___y_2968_, v___y_2957_, v___y_2962_, v___y_2965_, v___y_2966_, lean_box(0));
v___y_2803_ = v___y_2959_;
v___y_2804_ = v___y_2962_;
v___y_2805_ = v___y_2964_;
v___y_2806_ = v___y_2966_;
v___y_2807_ = v___y_2968_;
v___y_2808_ = v___y_2957_;
v___y_2809_ = v___y_2958_;
v___y_2810_ = v___y_2960_;
v___y_2811_ = v___y_2961_;
v___y_2812_ = v___y_2963_;
v___y_2813_ = v___y_2965_;
v___y_2814_ = v___y_2967_;
v___y_2815_ = v___x_2974_;
v___y_2816_ = v___x_2996_;
goto v___jp_2802_;
}
else
{
lean_inc_ref(v_run_x27_2987_);
v___y_2896_ = v_options_2982_;
v___y_2897_ = v___y_2959_;
v___y_2898_ = v___y_2962_;
v___y_2899_ = v___y_2964_;
v___y_2900_ = v___y_2966_;
v___y_2901_ = v___x_2991_;
v___y_2902_ = v___x_2990_;
v___y_2903_ = v___y_2968_;
v___y_2904_ = v___x_2993_;
v___y_2905_ = v___y_2957_;
v___y_2906_ = v___y_2958_;
v___y_2907_ = v_run_x27_2987_;
v___y_2908_ = v___y_2960_;
v___y_2909_ = v___y_2961_;
v___y_2910_ = v___f_2989_;
v___y_2911_ = v___y_2963_;
v___y_2912_ = v___y_2965_;
v___y_2913_ = v___y_2967_;
v___y_2914_ = v___x_2974_;
v___y_2915_ = v_hasTrace_2983_;
goto v___jp_2895_;
}
}
else
{
lean_inc_ref(v_run_x27_2987_);
v___y_2896_ = v_options_2982_;
v___y_2897_ = v___y_2959_;
v___y_2898_ = v___y_2962_;
v___y_2899_ = v___y_2964_;
v___y_2900_ = v___y_2966_;
v___y_2901_ = v___x_2991_;
v___y_2902_ = v___x_2990_;
v___y_2903_ = v___y_2968_;
v___y_2904_ = v___x_2993_;
v___y_2905_ = v___y_2957_;
v___y_2906_ = v___y_2958_;
v___y_2907_ = v_run_x27_2987_;
v___y_2908_ = v___y_2960_;
v___y_2909_ = v___y_2961_;
v___y_2910_ = v___f_2989_;
v___y_2911_ = v___y_2963_;
v___y_2912_ = v___y_2965_;
v___y_2913_ = v___y_2967_;
v___y_2914_ = v___x_2974_;
v___y_2915_ = v_hasTrace_2983_;
goto v___jp_2895_;
}
}
}
}
else
{
lean_object* v___x_2997_; lean_object* v___x_2999_; 
v___x_2997_ = lean_box(v___x_2974_);
if (v_isShared_2973_ == 0)
{
lean_ctor_set(v___x_2972_, 0, v___x_2997_);
v___x_2999_ = v___x_2972_;
goto v_reusejp_2998_;
}
else
{
lean_object* v_reuseFailAlloc_3000_; 
v_reuseFailAlloc_3000_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3000_, 0, v___x_2997_);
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
else
{
return v___y_2969_;
}
}
v___jp_3002_:
{
lean_object* v___x_3024_; double v___x_3025_; double v___x_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; 
v___x_3024_ = lean_io_get_num_heartbeats();
v___x_3025_ = lean_float_of_nat(v___y_3011_);
lean_dec(v___y_3011_);
v___x_3026_ = lean_float_of_nat(v___x_3024_);
lean_dec(v___x_3024_);
v___x_3027_ = lean_box_float(v___x_3025_);
v___x_3028_ = lean_box_float(v___x_3026_);
v___x_3029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3029_, 0, v___x_3027_);
lean_ctor_set(v___x_3029_, 1, v___x_3028_);
v___x_3030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3030_, 0, v_a_3023_);
lean_ctor_set(v___x_3030_, 1, v___x_3029_);
lean_inc_ref(v___y_3008_);
lean_inc(v___y_3022_);
v___x_3031_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_3022_, v___y_3018_, v___y_3008_, v___y_3019_, v___y_3010_, v___y_3012_, v___y_3014_, v___x_3030_, v___y_3016_, v___y_3013_, v___y_3021_, v___y_3003_, v___y_3015_, v___y_3017_, v___y_3007_, v___y_3009_, v___y_3004_, v___y_3020_, v___y_3006_);
v___y_2957_ = v___y_3009_;
v___y_2958_ = v___y_3013_;
v___y_2959_ = v___y_3003_;
v___y_2960_ = v___y_3015_;
v___y_2961_ = v___y_3016_;
v___y_2962_ = v___y_3004_;
v___y_2963_ = v___y_3017_;
v___y_2964_ = v___y_3005_;
v___y_2965_ = v___y_3020_;
v___y_2966_ = v___y_3006_;
v___y_2967_ = v___y_3021_;
v___y_2968_ = v___y_3007_;
v___y_2969_ = v___x_3031_;
goto v___jp_2956_;
}
v___jp_3032_:
{
lean_object* v___x_3054_; double v___x_3055_; double v___x_3056_; double v___x_3057_; double v___x_3058_; double v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; 
v___x_3054_ = lean_io_mono_nanos_now();
v___x_3055_ = lean_float_of_nat(v___y_3044_);
lean_dec(v___y_3044_);
v___x_3056_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_3057_ = lean_float_div(v___x_3055_, v___x_3056_);
v___x_3058_ = lean_float_of_nat(v___x_3054_);
lean_dec(v___x_3054_);
v___x_3059_ = lean_float_div(v___x_3058_, v___x_3056_);
v___x_3060_ = lean_box_float(v___x_3057_);
v___x_3061_ = lean_box_float(v___x_3059_);
v___x_3062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3062_, 0, v___x_3060_);
lean_ctor_set(v___x_3062_, 1, v___x_3061_);
v___x_3063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3063_, 0, v_a_3053_);
lean_ctor_set(v___x_3063_, 1, v___x_3062_);
lean_inc_ref(v___y_3038_);
lean_inc(v___y_3052_);
v___x_3064_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_3052_, v___y_3048_, v___y_3038_, v___y_3049_, v___y_3040_, v___y_3041_, v___y_3043_, v___x_3063_, v___y_3046_, v___y_3042_, v___y_3051_, v___y_3033_, v___y_3045_, v___y_3047_, v___y_3037_, v___y_3039_, v___y_3034_, v___y_3050_, v___y_3036_);
v___y_2957_ = v___y_3039_;
v___y_2958_ = v___y_3042_;
v___y_2959_ = v___y_3033_;
v___y_2960_ = v___y_3045_;
v___y_2961_ = v___y_3046_;
v___y_2962_ = v___y_3034_;
v___y_2963_ = v___y_3047_;
v___y_2964_ = v___y_3035_;
v___y_2965_ = v___y_3050_;
v___y_2966_ = v___y_3036_;
v___y_2967_ = v___y_3051_;
v___y_2968_ = v___y_3037_;
v___y_2969_ = v___x_3064_;
goto v___jp_2956_;
}
v___jp_3065_:
{
lean_object* v___x_3085_; lean_object* v_a_3086_; lean_object* v___x_3087_; uint8_t v___x_3088_; 
v___x_3085_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_3070_);
v_a_3086_ = lean_ctor_get(v___x_3085_, 0);
lean_inc(v_a_3086_);
lean_dec_ref(v___x_3085_);
v___x_3087_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3088_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_3081_, v___x_3087_);
if (v___x_3088_ == 0)
{
lean_object* v___x_3089_; lean_object* v___x_3090_; 
v___x_3089_ = lean_io_mono_nanos_now();
lean_inc(v___y_3070_);
lean_inc_ref(v___y_3082_);
lean_inc(v___y_3068_);
lean_inc_ref(v___y_3073_);
lean_inc(v___y_3071_);
lean_inc_ref(v___y_3080_);
lean_inc(v___y_3077_);
lean_inc_ref(v___y_3067_);
lean_inc(v___y_3083_);
lean_inc(v___y_3075_);
lean_inc_ref(v___y_3078_);
v___x_3090_ = lean_apply_12(v___y_3066_, v___y_3078_, v___y_3075_, v___y_3083_, v___y_3067_, v___y_3077_, v___y_3080_, v___y_3071_, v___y_3073_, v___y_3068_, v___y_3082_, v___y_3070_, lean_box(0));
if (lean_obj_tag(v___x_3090_) == 0)
{
lean_object* v_a_3091_; lean_object* v___x_3093_; uint8_t v_isShared_3094_; uint8_t v_isSharedCheck_3098_; 
v_a_3091_ = lean_ctor_get(v___x_3090_, 0);
v_isSharedCheck_3098_ = !lean_is_exclusive(v___x_3090_);
if (v_isSharedCheck_3098_ == 0)
{
v___x_3093_ = v___x_3090_;
v_isShared_3094_ = v_isSharedCheck_3098_;
goto v_resetjp_3092_;
}
else
{
lean_inc(v_a_3091_);
lean_dec(v___x_3090_);
v___x_3093_ = lean_box(0);
v_isShared_3094_ = v_isSharedCheck_3098_;
goto v_resetjp_3092_;
}
v_resetjp_3092_:
{
lean_object* v___x_3096_; 
if (v_isShared_3094_ == 0)
{
lean_ctor_set_tag(v___x_3093_, 1);
v___x_3096_ = v___x_3093_;
goto v_reusejp_3095_;
}
else
{
lean_object* v_reuseFailAlloc_3097_; 
v_reuseFailAlloc_3097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3097_, 0, v_a_3091_);
v___x_3096_ = v_reuseFailAlloc_3097_;
goto v_reusejp_3095_;
}
v_reusejp_3095_:
{
v___y_3033_ = v___y_3067_;
v___y_3034_ = v___y_3068_;
v___y_3035_ = v___y_3069_;
v___y_3036_ = v___y_3070_;
v___y_3037_ = v___y_3071_;
v___y_3038_ = v___y_3072_;
v___y_3039_ = v___y_3073_;
v___y_3040_ = v___y_3074_;
v___y_3041_ = v_a_3086_;
v___y_3042_ = v___y_3075_;
v___y_3043_ = v___y_3076_;
v___y_3044_ = v___x_3089_;
v___y_3045_ = v___y_3077_;
v___y_3046_ = v___y_3078_;
v___y_3047_ = v___y_3080_;
v___y_3048_ = v___y_3079_;
v___y_3049_ = v___y_3081_;
v___y_3050_ = v___y_3082_;
v___y_3051_ = v___y_3083_;
v___y_3052_ = v___y_3084_;
v_a_3053_ = v___x_3096_;
goto v___jp_3032_;
}
}
}
else
{
lean_object* v_a_3099_; lean_object* v___x_3101_; uint8_t v_isShared_3102_; uint8_t v_isSharedCheck_3106_; 
v_a_3099_ = lean_ctor_get(v___x_3090_, 0);
v_isSharedCheck_3106_ = !lean_is_exclusive(v___x_3090_);
if (v_isSharedCheck_3106_ == 0)
{
v___x_3101_ = v___x_3090_;
v_isShared_3102_ = v_isSharedCheck_3106_;
goto v_resetjp_3100_;
}
else
{
lean_inc(v_a_3099_);
lean_dec(v___x_3090_);
v___x_3101_ = lean_box(0);
v_isShared_3102_ = v_isSharedCheck_3106_;
goto v_resetjp_3100_;
}
v_resetjp_3100_:
{
lean_object* v___x_3104_; 
if (v_isShared_3102_ == 0)
{
lean_ctor_set_tag(v___x_3101_, 0);
v___x_3104_ = v___x_3101_;
goto v_reusejp_3103_;
}
else
{
lean_object* v_reuseFailAlloc_3105_; 
v_reuseFailAlloc_3105_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3105_, 0, v_a_3099_);
v___x_3104_ = v_reuseFailAlloc_3105_;
goto v_reusejp_3103_;
}
v_reusejp_3103_:
{
v___y_3033_ = v___y_3067_;
v___y_3034_ = v___y_3068_;
v___y_3035_ = v___y_3069_;
v___y_3036_ = v___y_3070_;
v___y_3037_ = v___y_3071_;
v___y_3038_ = v___y_3072_;
v___y_3039_ = v___y_3073_;
v___y_3040_ = v___y_3074_;
v___y_3041_ = v_a_3086_;
v___y_3042_ = v___y_3075_;
v___y_3043_ = v___y_3076_;
v___y_3044_ = v___x_3089_;
v___y_3045_ = v___y_3077_;
v___y_3046_ = v___y_3078_;
v___y_3047_ = v___y_3080_;
v___y_3048_ = v___y_3079_;
v___y_3049_ = v___y_3081_;
v___y_3050_ = v___y_3082_;
v___y_3051_ = v___y_3083_;
v___y_3052_ = v___y_3084_;
v_a_3053_ = v___x_3104_;
goto v___jp_3032_;
}
}
}
}
else
{
lean_object* v___x_3107_; lean_object* v___x_3108_; 
v___x_3107_ = lean_io_get_num_heartbeats();
lean_inc(v___y_3070_);
lean_inc_ref(v___y_3082_);
lean_inc(v___y_3068_);
lean_inc_ref(v___y_3073_);
lean_inc(v___y_3071_);
lean_inc_ref(v___y_3080_);
lean_inc(v___y_3077_);
lean_inc_ref(v___y_3067_);
lean_inc(v___y_3083_);
lean_inc(v___y_3075_);
lean_inc_ref(v___y_3078_);
v___x_3108_ = lean_apply_12(v___y_3066_, v___y_3078_, v___y_3075_, v___y_3083_, v___y_3067_, v___y_3077_, v___y_3080_, v___y_3071_, v___y_3073_, v___y_3068_, v___y_3082_, v___y_3070_, lean_box(0));
if (lean_obj_tag(v___x_3108_) == 0)
{
lean_object* v_a_3109_; lean_object* v___x_3111_; uint8_t v_isShared_3112_; uint8_t v_isSharedCheck_3116_; 
v_a_3109_ = lean_ctor_get(v___x_3108_, 0);
v_isSharedCheck_3116_ = !lean_is_exclusive(v___x_3108_);
if (v_isSharedCheck_3116_ == 0)
{
v___x_3111_ = v___x_3108_;
v_isShared_3112_ = v_isSharedCheck_3116_;
goto v_resetjp_3110_;
}
else
{
lean_inc(v_a_3109_);
lean_dec(v___x_3108_);
v___x_3111_ = lean_box(0);
v_isShared_3112_ = v_isSharedCheck_3116_;
goto v_resetjp_3110_;
}
v_resetjp_3110_:
{
lean_object* v___x_3114_; 
if (v_isShared_3112_ == 0)
{
lean_ctor_set_tag(v___x_3111_, 1);
v___x_3114_ = v___x_3111_;
goto v_reusejp_3113_;
}
else
{
lean_object* v_reuseFailAlloc_3115_; 
v_reuseFailAlloc_3115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3115_, 0, v_a_3109_);
v___x_3114_ = v_reuseFailAlloc_3115_;
goto v_reusejp_3113_;
}
v_reusejp_3113_:
{
v___y_3003_ = v___y_3067_;
v___y_3004_ = v___y_3068_;
v___y_3005_ = v___y_3069_;
v___y_3006_ = v___y_3070_;
v___y_3007_ = v___y_3071_;
v___y_3008_ = v___y_3072_;
v___y_3009_ = v___y_3073_;
v___y_3010_ = v___y_3074_;
v___y_3011_ = v___x_3107_;
v___y_3012_ = v_a_3086_;
v___y_3013_ = v___y_3075_;
v___y_3014_ = v___y_3076_;
v___y_3015_ = v___y_3077_;
v___y_3016_ = v___y_3078_;
v___y_3017_ = v___y_3080_;
v___y_3018_ = v___y_3079_;
v___y_3019_ = v___y_3081_;
v___y_3020_ = v___y_3082_;
v___y_3021_ = v___y_3083_;
v___y_3022_ = v___y_3084_;
v_a_3023_ = v___x_3114_;
goto v___jp_3002_;
}
}
}
else
{
lean_object* v_a_3117_; lean_object* v___x_3119_; uint8_t v_isShared_3120_; uint8_t v_isSharedCheck_3124_; 
v_a_3117_ = lean_ctor_get(v___x_3108_, 0);
v_isSharedCheck_3124_ = !lean_is_exclusive(v___x_3108_);
if (v_isSharedCheck_3124_ == 0)
{
v___x_3119_ = v___x_3108_;
v_isShared_3120_ = v_isSharedCheck_3124_;
goto v_resetjp_3118_;
}
else
{
lean_inc(v_a_3117_);
lean_dec(v___x_3108_);
v___x_3119_ = lean_box(0);
v_isShared_3120_ = v_isSharedCheck_3124_;
goto v_resetjp_3118_;
}
v_resetjp_3118_:
{
lean_object* v___x_3122_; 
if (v_isShared_3120_ == 0)
{
lean_ctor_set_tag(v___x_3119_, 0);
v___x_3122_ = v___x_3119_;
goto v_reusejp_3121_;
}
else
{
lean_object* v_reuseFailAlloc_3123_; 
v_reuseFailAlloc_3123_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3123_, 0, v_a_3117_);
v___x_3122_ = v_reuseFailAlloc_3123_;
goto v_reusejp_3121_;
}
v_reusejp_3121_:
{
v___y_3003_ = v___y_3067_;
v___y_3004_ = v___y_3068_;
v___y_3005_ = v___y_3069_;
v___y_3006_ = v___y_3070_;
v___y_3007_ = v___y_3071_;
v___y_3008_ = v___y_3072_;
v___y_3009_ = v___y_3073_;
v___y_3010_ = v___y_3074_;
v___y_3011_ = v___x_3107_;
v___y_3012_ = v_a_3086_;
v___y_3013_ = v___y_3075_;
v___y_3014_ = v___y_3076_;
v___y_3015_ = v___y_3077_;
v___y_3016_ = v___y_3078_;
v___y_3017_ = v___y_3080_;
v___y_3018_ = v___y_3079_;
v___y_3019_ = v___y_3081_;
v___y_3020_ = v___y_3082_;
v___y_3021_ = v___y_3083_;
v___y_3022_ = v___y_3084_;
v_a_3023_ = v___x_3122_;
goto v___jp_3002_;
}
}
}
}
}
v___jp_3125_:
{
lean_object* v___x_3138_; lean_object* v_toCold_3139_; lean_object* v_options_3140_; uint8_t v_hasTrace_3141_; 
v___x_3138_ = l_Lean_Meta_Tactic_BVDecide_Normalize_reductionPass;
v_toCold_3139_ = lean_ctor_get(v___y_3136_, 0);
v_options_3140_ = lean_ctor_get(v_toCold_3139_, 2);
v_hasTrace_3141_ = lean_ctor_get_uint8(v_options_3140_, sizeof(void*)*1);
if (v_hasTrace_3141_ == 0)
{
lean_object* v_run_x27_3142_; lean_object* v___x_3143_; 
v_run_x27_3142_ = lean_ctor_get(v___x_3138_, 1);
lean_inc_ref(v_run_x27_3142_);
lean_inc(v___y_3137_);
lean_inc_ref(v___y_3136_);
lean_inc(v___y_3135_);
lean_inc_ref(v___y_3134_);
lean_inc(v___y_3133_);
lean_inc_ref(v___y_3132_);
lean_inc(v___y_3131_);
lean_inc_ref(v___y_3130_);
lean_inc(v___y_3129_);
lean_inc(v___y_3128_);
lean_inc_ref(v___y_3127_);
v___x_3143_ = lean_apply_12(v_run_x27_3142_, v___y_3127_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_, v___y_3132_, v___y_3133_, v___y_3134_, v___y_3135_, v___y_3136_, v___y_3137_, lean_box(0));
v___y_2957_ = v___y_3134_;
v___y_2958_ = v___y_3128_;
v___y_2959_ = v___y_3130_;
v___y_2960_ = v___y_3131_;
v___y_2961_ = v___y_3127_;
v___y_2962_ = v___y_3135_;
v___y_2963_ = v___y_3132_;
v___y_2964_ = v___y_3126_;
v___y_2965_ = v___y_3136_;
v___y_2966_ = v___y_3137_;
v___y_2967_ = v___y_3129_;
v___y_2968_ = v___y_3133_;
v___y_2969_ = v___x_3143_;
goto v___jp_2956_;
}
else
{
lean_object* v_name_3144_; lean_object* v_run_x27_3145_; lean_object* v_inheritedTraceOptions_3146_; lean_object* v___f_3147_; lean_object* v___x_3148_; lean_object* v___x_3149_; lean_object* v___x_3150_; uint8_t v___x_3151_; 
v_name_3144_ = lean_ctor_get(v___x_3138_, 0);
v_run_x27_3145_ = lean_ctor_get(v___x_3138_, 1);
v_inheritedTraceOptions_3146_ = lean_ctor_get(v_toCold_3139_, 11);
lean_inc(v_name_3144_);
v___f_3147_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_3147_, 0, v_name_3144_);
v___x_3148_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_3149_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_3150_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_3151_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3146_, v_options_3140_, v___x_3150_);
if (v___x_3151_ == 0)
{
lean_object* v___x_3152_; uint8_t v___x_3153_; 
v___x_3152_ = l_Lean_trace_profiler;
v___x_3153_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_3140_, v___x_3152_);
if (v___x_3153_ == 0)
{
lean_object* v___x_3154_; 
lean_dec_ref(v___f_3147_);
lean_inc_ref(v_run_x27_3145_);
lean_inc(v___y_3137_);
lean_inc_ref(v___y_3136_);
lean_inc(v___y_3135_);
lean_inc_ref(v___y_3134_);
lean_inc(v___y_3133_);
lean_inc_ref(v___y_3132_);
lean_inc(v___y_3131_);
lean_inc_ref(v___y_3130_);
lean_inc(v___y_3129_);
lean_inc(v___y_3128_);
lean_inc_ref(v___y_3127_);
v___x_3154_ = lean_apply_12(v_run_x27_3145_, v___y_3127_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_, v___y_3132_, v___y_3133_, v___y_3134_, v___y_3135_, v___y_3136_, v___y_3137_, lean_box(0));
v___y_2957_ = v___y_3134_;
v___y_2958_ = v___y_3128_;
v___y_2959_ = v___y_3130_;
v___y_2960_ = v___y_3131_;
v___y_2961_ = v___y_3127_;
v___y_2962_ = v___y_3135_;
v___y_2963_ = v___y_3132_;
v___y_2964_ = v___y_3126_;
v___y_2965_ = v___y_3136_;
v___y_2966_ = v___y_3137_;
v___y_2967_ = v___y_3129_;
v___y_2968_ = v___y_3133_;
v___y_2969_ = v___x_3154_;
goto v___jp_2956_;
}
else
{
lean_inc_ref(v_run_x27_3145_);
v___y_3066_ = v_run_x27_3145_;
v___y_3067_ = v___y_3130_;
v___y_3068_ = v___y_3135_;
v___y_3069_ = v___y_3126_;
v___y_3070_ = v___y_3137_;
v___y_3071_ = v___y_3133_;
v___y_3072_ = v___x_3149_;
v___y_3073_ = v___y_3134_;
v___y_3074_ = v___x_3151_;
v___y_3075_ = v___y_3128_;
v___y_3076_ = v___f_3147_;
v___y_3077_ = v___y_3131_;
v___y_3078_ = v___y_3127_;
v___y_3079_ = v_hasTrace_3141_;
v___y_3080_ = v___y_3132_;
v___y_3081_ = v_options_3140_;
v___y_3082_ = v___y_3136_;
v___y_3083_ = v___y_3129_;
v___y_3084_ = v___x_3148_;
goto v___jp_3065_;
}
}
else
{
lean_inc_ref(v_run_x27_3145_);
v___y_3066_ = v_run_x27_3145_;
v___y_3067_ = v___y_3130_;
v___y_3068_ = v___y_3135_;
v___y_3069_ = v___y_3126_;
v___y_3070_ = v___y_3137_;
v___y_3071_ = v___y_3133_;
v___y_3072_ = v___x_3149_;
v___y_3073_ = v___y_3134_;
v___y_3074_ = v___x_3151_;
v___y_3075_ = v___y_3128_;
v___y_3076_ = v___f_3147_;
v___y_3077_ = v___y_3131_;
v___y_3078_ = v___y_3127_;
v___y_3079_ = v_hasTrace_3141_;
v___y_3080_ = v___y_3132_;
v___y_3081_ = v_options_3140_;
v___y_3082_ = v___y_3136_;
v___y_3083_ = v___y_3129_;
v___y_3084_ = v___x_3148_;
goto v___jp_3065_;
}
}
}
v___jp_3155_:
{
if (lean_obj_tag(v___y_3169_) == 0)
{
lean_object* v_a_3170_; lean_object* v___x_3172_; uint8_t v_isShared_3173_; uint8_t v_isSharedCheck_3179_; 
v_a_3170_ = lean_ctor_get(v___y_3169_, 0);
v_isSharedCheck_3179_ = !lean_is_exclusive(v___y_3169_);
if (v_isSharedCheck_3179_ == 0)
{
v___x_3172_ = v___y_3169_;
v_isShared_3173_ = v_isSharedCheck_3179_;
goto v_resetjp_3171_;
}
else
{
lean_inc(v_a_3170_);
lean_dec(v___y_3169_);
v___x_3172_ = lean_box(0);
v_isShared_3173_ = v_isSharedCheck_3179_;
goto v_resetjp_3171_;
}
v_resetjp_3171_:
{
uint8_t v___x_3174_; 
v___x_3174_ = lean_unbox(v_a_3170_);
lean_dec(v_a_3170_);
if (v___x_3174_ == 0)
{
lean_del_object(v___x_3172_);
v___y_3126_ = v___y_3162_;
v___y_3127_ = v___y_3164_;
v___y_3128_ = v___y_3156_;
v___y_3129_ = v___y_3165_;
v___y_3130_ = v___y_3167_;
v___y_3131_ = v___y_3166_;
v___y_3132_ = v___y_3157_;
v___y_3133_ = v___y_3163_;
v___y_3134_ = v___y_3159_;
v___y_3135_ = v___y_3160_;
v___y_3136_ = v___y_3161_;
v___y_3137_ = v___y_3158_;
goto v___jp_3125_;
}
else
{
lean_object* v___x_3175_; lean_object* v___x_3177_; 
v___x_3175_ = lean_box(v___y_3168_);
if (v_isShared_3173_ == 0)
{
lean_ctor_set(v___x_3172_, 0, v___x_3175_);
v___x_3177_ = v___x_3172_;
goto v_reusejp_3176_;
}
else
{
lean_object* v_reuseFailAlloc_3178_; 
v_reuseFailAlloc_3178_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3178_, 0, v___x_3175_);
v___x_3177_ = v_reuseFailAlloc_3178_;
goto v_reusejp_3176_;
}
v_reusejp_3176_:
{
return v___x_3177_;
}
}
}
}
else
{
return v___y_3169_;
}
}
v___jp_3180_:
{
lean_object* v___x_3203_; double v___x_3204_; double v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v___x_3209_; lean_object* v___x_3210_; 
v___x_3203_ = lean_io_get_num_heartbeats();
v___x_3204_ = lean_float_of_nat(v___y_3183_);
lean_dec(v___y_3183_);
v___x_3205_ = lean_float_of_nat(v___x_3203_);
lean_dec(v___x_3203_);
v___x_3206_ = lean_box_float(v___x_3204_);
v___x_3207_ = lean_box_float(v___x_3205_);
v___x_3208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3208_, 0, v___x_3206_);
lean_ctor_set(v___x_3208_, 1, v___x_3207_);
v___x_3209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3209_, 0, v_a_3202_);
lean_ctor_set(v___x_3209_, 1, v___x_3208_);
lean_inc_ref(v___y_3181_);
lean_inc(v___y_3196_);
v___x_3210_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_3196_, v___y_3186_, v___y_3181_, v___y_3191_, v___y_3192_, v___y_3197_, v___y_3194_, v___x_3209_, v___y_3195_, v___y_3182_, v___y_3198_, v___y_3200_, v___y_3199_, v___y_3184_, v___y_3193_, v___y_3188_, v___y_3187_, v___y_3190_, v___y_3185_);
v___y_3156_ = v___y_3182_;
v___y_3157_ = v___y_3184_;
v___y_3158_ = v___y_3185_;
v___y_3159_ = v___y_3188_;
v___y_3160_ = v___y_3187_;
v___y_3161_ = v___y_3190_;
v___y_3162_ = v___y_3189_;
v___y_3163_ = v___y_3193_;
v___y_3164_ = v___y_3195_;
v___y_3165_ = v___y_3198_;
v___y_3166_ = v___y_3199_;
v___y_3167_ = v___y_3200_;
v___y_3168_ = v___y_3201_;
v___y_3169_ = v___x_3210_;
goto v___jp_3155_;
}
v___jp_3211_:
{
lean_object* v___x_3234_; double v___x_3235_; double v___x_3236_; double v___x_3237_; double v___x_3238_; double v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; 
v___x_3234_ = lean_io_mono_nanos_now();
v___x_3235_ = lean_float_of_nat(v___y_3214_);
lean_dec(v___y_3214_);
v___x_3236_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_3237_ = lean_float_div(v___x_3235_, v___x_3236_);
v___x_3238_ = lean_float_of_nat(v___x_3234_);
lean_dec(v___x_3234_);
v___x_3239_ = lean_float_div(v___x_3238_, v___x_3236_);
v___x_3240_ = lean_box_float(v___x_3237_);
v___x_3241_ = lean_box_float(v___x_3239_);
v___x_3242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3242_, 0, v___x_3240_);
lean_ctor_set(v___x_3242_, 1, v___x_3241_);
v___x_3243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3243_, 0, v_a_3233_);
lean_ctor_set(v___x_3243_, 1, v___x_3242_);
lean_inc_ref(v___y_3212_);
lean_inc(v___y_3227_);
v___x_3244_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_3227_, v___y_3217_, v___y_3212_, v___y_3222_, v___y_3223_, v___y_3228_, v___y_3225_, v___x_3243_, v___y_3226_, v___y_3213_, v___y_3229_, v___y_3231_, v___y_3230_, v___y_3215_, v___y_3224_, v___y_3219_, v___y_3218_, v___y_3221_, v___y_3216_);
v___y_3156_ = v___y_3213_;
v___y_3157_ = v___y_3215_;
v___y_3158_ = v___y_3216_;
v___y_3159_ = v___y_3219_;
v___y_3160_ = v___y_3218_;
v___y_3161_ = v___y_3221_;
v___y_3162_ = v___y_3220_;
v___y_3163_ = v___y_3224_;
v___y_3164_ = v___y_3226_;
v___y_3165_ = v___y_3229_;
v___y_3166_ = v___y_3230_;
v___y_3167_ = v___y_3231_;
v___y_3168_ = v___y_3232_;
v___y_3169_ = v___x_3244_;
goto v___jp_3155_;
}
v___jp_3245_:
{
lean_object* v___x_3266_; lean_object* v_a_3267_; lean_object* v___x_3268_; uint8_t v___x_3269_; 
v___x_3266_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_3249_);
v_a_3267_ = lean_ctor_get(v___x_3266_, 0);
lean_inc(v_a_3267_);
lean_dec_ref(v___x_3266_);
v___x_3268_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3269_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_3255_, v___x_3268_);
if (v___x_3269_ == 0)
{
lean_object* v___x_3270_; lean_object* v___x_3271_; 
v___x_3270_ = lean_io_mono_nanos_now();
lean_inc(v___y_3249_);
lean_inc_ref(v___y_3254_);
lean_inc(v___y_3251_);
lean_inc_ref(v___y_3252_);
lean_inc(v___y_3257_);
lean_inc_ref(v___y_3248_);
lean_inc(v___y_3263_);
lean_inc_ref(v___y_3264_);
lean_inc(v___y_3262_);
lean_inc(v___y_3247_);
lean_inc_ref(v___y_3260_);
v___x_3271_ = lean_apply_12(v___y_3259_, v___y_3260_, v___y_3247_, v___y_3262_, v___y_3264_, v___y_3263_, v___y_3248_, v___y_3257_, v___y_3252_, v___y_3251_, v___y_3254_, v___y_3249_, lean_box(0));
if (lean_obj_tag(v___x_3271_) == 0)
{
lean_object* v_a_3272_; lean_object* v___x_3274_; uint8_t v_isShared_3275_; uint8_t v_isSharedCheck_3279_; 
v_a_3272_ = lean_ctor_get(v___x_3271_, 0);
v_isSharedCheck_3279_ = !lean_is_exclusive(v___x_3271_);
if (v_isSharedCheck_3279_ == 0)
{
v___x_3274_ = v___x_3271_;
v_isShared_3275_ = v_isSharedCheck_3279_;
goto v_resetjp_3273_;
}
else
{
lean_inc(v_a_3272_);
lean_dec(v___x_3271_);
v___x_3274_ = lean_box(0);
v_isShared_3275_ = v_isSharedCheck_3279_;
goto v_resetjp_3273_;
}
v_resetjp_3273_:
{
lean_object* v___x_3277_; 
if (v_isShared_3275_ == 0)
{
lean_ctor_set_tag(v___x_3274_, 1);
v___x_3277_ = v___x_3274_;
goto v_reusejp_3276_;
}
else
{
lean_object* v_reuseFailAlloc_3278_; 
v_reuseFailAlloc_3278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3278_, 0, v_a_3272_);
v___x_3277_ = v_reuseFailAlloc_3278_;
goto v_reusejp_3276_;
}
v_reusejp_3276_:
{
v___y_3212_ = v___y_3246_;
v___y_3213_ = v___y_3247_;
v___y_3214_ = v___x_3270_;
v___y_3215_ = v___y_3248_;
v___y_3216_ = v___y_3249_;
v___y_3217_ = v___y_3250_;
v___y_3218_ = v___y_3251_;
v___y_3219_ = v___y_3252_;
v___y_3220_ = v___y_3253_;
v___y_3221_ = v___y_3254_;
v___y_3222_ = v___y_3255_;
v___y_3223_ = v___y_3256_;
v___y_3224_ = v___y_3257_;
v___y_3225_ = v___y_3258_;
v___y_3226_ = v___y_3260_;
v___y_3227_ = v___y_3261_;
v___y_3228_ = v_a_3267_;
v___y_3229_ = v___y_3262_;
v___y_3230_ = v___y_3263_;
v___y_3231_ = v___y_3264_;
v___y_3232_ = v___y_3265_;
v_a_3233_ = v___x_3277_;
goto v___jp_3211_;
}
}
}
else
{
lean_object* v_a_3280_; lean_object* v___x_3282_; uint8_t v_isShared_3283_; uint8_t v_isSharedCheck_3287_; 
v_a_3280_ = lean_ctor_get(v___x_3271_, 0);
v_isSharedCheck_3287_ = !lean_is_exclusive(v___x_3271_);
if (v_isSharedCheck_3287_ == 0)
{
v___x_3282_ = v___x_3271_;
v_isShared_3283_ = v_isSharedCheck_3287_;
goto v_resetjp_3281_;
}
else
{
lean_inc(v_a_3280_);
lean_dec(v___x_3271_);
v___x_3282_ = lean_box(0);
v_isShared_3283_ = v_isSharedCheck_3287_;
goto v_resetjp_3281_;
}
v_resetjp_3281_:
{
lean_object* v___x_3285_; 
if (v_isShared_3283_ == 0)
{
lean_ctor_set_tag(v___x_3282_, 0);
v___x_3285_ = v___x_3282_;
goto v_reusejp_3284_;
}
else
{
lean_object* v_reuseFailAlloc_3286_; 
v_reuseFailAlloc_3286_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3286_, 0, v_a_3280_);
v___x_3285_ = v_reuseFailAlloc_3286_;
goto v_reusejp_3284_;
}
v_reusejp_3284_:
{
v___y_3212_ = v___y_3246_;
v___y_3213_ = v___y_3247_;
v___y_3214_ = v___x_3270_;
v___y_3215_ = v___y_3248_;
v___y_3216_ = v___y_3249_;
v___y_3217_ = v___y_3250_;
v___y_3218_ = v___y_3251_;
v___y_3219_ = v___y_3252_;
v___y_3220_ = v___y_3253_;
v___y_3221_ = v___y_3254_;
v___y_3222_ = v___y_3255_;
v___y_3223_ = v___y_3256_;
v___y_3224_ = v___y_3257_;
v___y_3225_ = v___y_3258_;
v___y_3226_ = v___y_3260_;
v___y_3227_ = v___y_3261_;
v___y_3228_ = v_a_3267_;
v___y_3229_ = v___y_3262_;
v___y_3230_ = v___y_3263_;
v___y_3231_ = v___y_3264_;
v___y_3232_ = v___y_3265_;
v_a_3233_ = v___x_3285_;
goto v___jp_3211_;
}
}
}
}
else
{
lean_object* v___x_3288_; lean_object* v___x_3289_; 
v___x_3288_ = lean_io_get_num_heartbeats();
lean_inc(v___y_3249_);
lean_inc_ref(v___y_3254_);
lean_inc(v___y_3251_);
lean_inc_ref(v___y_3252_);
lean_inc(v___y_3257_);
lean_inc_ref(v___y_3248_);
lean_inc(v___y_3263_);
lean_inc_ref(v___y_3264_);
lean_inc(v___y_3262_);
lean_inc(v___y_3247_);
lean_inc_ref(v___y_3260_);
v___x_3289_ = lean_apply_12(v___y_3259_, v___y_3260_, v___y_3247_, v___y_3262_, v___y_3264_, v___y_3263_, v___y_3248_, v___y_3257_, v___y_3252_, v___y_3251_, v___y_3254_, v___y_3249_, lean_box(0));
if (lean_obj_tag(v___x_3289_) == 0)
{
lean_object* v_a_3290_; lean_object* v___x_3292_; uint8_t v_isShared_3293_; uint8_t v_isSharedCheck_3297_; 
v_a_3290_ = lean_ctor_get(v___x_3289_, 0);
v_isSharedCheck_3297_ = !lean_is_exclusive(v___x_3289_);
if (v_isSharedCheck_3297_ == 0)
{
v___x_3292_ = v___x_3289_;
v_isShared_3293_ = v_isSharedCheck_3297_;
goto v_resetjp_3291_;
}
else
{
lean_inc(v_a_3290_);
lean_dec(v___x_3289_);
v___x_3292_ = lean_box(0);
v_isShared_3293_ = v_isSharedCheck_3297_;
goto v_resetjp_3291_;
}
v_resetjp_3291_:
{
lean_object* v___x_3295_; 
if (v_isShared_3293_ == 0)
{
lean_ctor_set_tag(v___x_3292_, 1);
v___x_3295_ = v___x_3292_;
goto v_reusejp_3294_;
}
else
{
lean_object* v_reuseFailAlloc_3296_; 
v_reuseFailAlloc_3296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3296_, 0, v_a_3290_);
v___x_3295_ = v_reuseFailAlloc_3296_;
goto v_reusejp_3294_;
}
v_reusejp_3294_:
{
v___y_3181_ = v___y_3246_;
v___y_3182_ = v___y_3247_;
v___y_3183_ = v___x_3288_;
v___y_3184_ = v___y_3248_;
v___y_3185_ = v___y_3249_;
v___y_3186_ = v___y_3250_;
v___y_3187_ = v___y_3251_;
v___y_3188_ = v___y_3252_;
v___y_3189_ = v___y_3253_;
v___y_3190_ = v___y_3254_;
v___y_3191_ = v___y_3255_;
v___y_3192_ = v___y_3256_;
v___y_3193_ = v___y_3257_;
v___y_3194_ = v___y_3258_;
v___y_3195_ = v___y_3260_;
v___y_3196_ = v___y_3261_;
v___y_3197_ = v_a_3267_;
v___y_3198_ = v___y_3262_;
v___y_3199_ = v___y_3263_;
v___y_3200_ = v___y_3264_;
v___y_3201_ = v___y_3265_;
v_a_3202_ = v___x_3295_;
goto v___jp_3180_;
}
}
}
else
{
lean_object* v_a_3298_; lean_object* v___x_3300_; uint8_t v_isShared_3301_; uint8_t v_isSharedCheck_3305_; 
v_a_3298_ = lean_ctor_get(v___x_3289_, 0);
v_isSharedCheck_3305_ = !lean_is_exclusive(v___x_3289_);
if (v_isSharedCheck_3305_ == 0)
{
v___x_3300_ = v___x_3289_;
v_isShared_3301_ = v_isSharedCheck_3305_;
goto v_resetjp_3299_;
}
else
{
lean_inc(v_a_3298_);
lean_dec(v___x_3289_);
v___x_3300_ = lean_box(0);
v_isShared_3301_ = v_isSharedCheck_3305_;
goto v_resetjp_3299_;
}
v_resetjp_3299_:
{
lean_object* v___x_3303_; 
if (v_isShared_3301_ == 0)
{
lean_ctor_set_tag(v___x_3300_, 0);
v___x_3303_ = v___x_3300_;
goto v_reusejp_3302_;
}
else
{
lean_object* v_reuseFailAlloc_3304_; 
v_reuseFailAlloc_3304_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3304_, 0, v_a_3298_);
v___x_3303_ = v_reuseFailAlloc_3304_;
goto v_reusejp_3302_;
}
v_reusejp_3302_:
{
v___y_3181_ = v___y_3246_;
v___y_3182_ = v___y_3247_;
v___y_3183_ = v___x_3288_;
v___y_3184_ = v___y_3248_;
v___y_3185_ = v___y_3249_;
v___y_3186_ = v___y_3250_;
v___y_3187_ = v___y_3251_;
v___y_3188_ = v___y_3252_;
v___y_3189_ = v___y_3253_;
v___y_3190_ = v___y_3254_;
v___y_3191_ = v___y_3255_;
v___y_3192_ = v___y_3256_;
v___y_3193_ = v___y_3257_;
v___y_3194_ = v___y_3258_;
v___y_3195_ = v___y_3260_;
v___y_3196_ = v___y_3261_;
v___y_3197_ = v_a_3267_;
v___y_3198_ = v___y_3262_;
v___y_3199_ = v___y_3263_;
v___y_3200_ = v___y_3264_;
v___y_3201_ = v___y_3265_;
v_a_3202_ = v___x_3303_;
goto v___jp_3180_;
}
}
}
}
}
v___jp_3306_:
{
lean_object* v___x_3319_; lean_object* v_toCold_3320_; lean_object* v_options_3321_; lean_object* v_name_3322_; lean_object* v_run_x27_3323_; lean_object* v_inheritedTraceOptions_3324_; uint8_t v_hasTrace_3325_; uint8_t v___x_3326_; 
v___x_3319_ = l_Lean_Meta_Tactic_BVDecide_Normalize_typeAnalysisPass;
v_toCold_3320_ = lean_ctor_get(v___y_3312_, 0);
v_options_3321_ = lean_ctor_get(v_toCold_3320_, 2);
v_name_3322_ = lean_ctor_get(v___x_3319_, 0);
v_run_x27_3323_ = lean_ctor_get(v___x_3319_, 1);
v_inheritedTraceOptions_3324_ = lean_ctor_get(v_toCold_3320_, 11);
v_hasTrace_3325_ = lean_ctor_get_uint8(v_options_3321_, sizeof(void*)*1);
v___x_3326_ = 1;
if (v_hasTrace_3325_ == 0)
{
lean_object* v___x_3327_; 
lean_inc_ref(v_run_x27_3323_);
lean_inc(v___y_3309_);
lean_inc_ref(v___y_3312_);
lean_inc(v___y_3311_);
lean_inc_ref(v___y_3310_);
lean_inc(v___y_3314_);
lean_inc_ref(v___y_3308_);
lean_inc(v___y_3317_);
lean_inc_ref(v___y_3318_);
lean_inc(v___y_3316_);
lean_inc(v___y_3307_);
lean_inc_ref(v___y_3315_);
v___x_3327_ = lean_apply_12(v_run_x27_3323_, v___y_3315_, v___y_3307_, v___y_3316_, v___y_3318_, v___y_3317_, v___y_3308_, v___y_3314_, v___y_3310_, v___y_3311_, v___y_3312_, v___y_3309_, lean_box(0));
v___y_3156_ = v___y_3307_;
v___y_3157_ = v___y_3308_;
v___y_3158_ = v___y_3309_;
v___y_3159_ = v___y_3310_;
v___y_3160_ = v___y_3311_;
v___y_3161_ = v___y_3312_;
v___y_3162_ = v___y_3313_;
v___y_3163_ = v___y_3314_;
v___y_3164_ = v___y_3315_;
v___y_3165_ = v___y_3316_;
v___y_3166_ = v___y_3317_;
v___y_3167_ = v___y_3318_;
v___y_3168_ = v___x_3326_;
v___y_3169_ = v___x_3327_;
goto v___jp_3155_;
}
else
{
lean_object* v___f_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; uint8_t v___x_3332_; 
lean_inc(v_name_3322_);
v___f_3328_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_3328_, 0, v_name_3322_);
v___x_3329_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_3330_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_3331_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_3332_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3324_, v_options_3321_, v___x_3331_);
if (v___x_3332_ == 0)
{
lean_object* v___x_3333_; uint8_t v___x_3334_; 
v___x_3333_ = l_Lean_trace_profiler;
v___x_3334_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_3321_, v___x_3333_);
if (v___x_3334_ == 0)
{
lean_object* v___x_3335_; 
lean_dec_ref(v___f_3328_);
lean_inc_ref(v_run_x27_3323_);
lean_inc(v___y_3309_);
lean_inc_ref(v___y_3312_);
lean_inc(v___y_3311_);
lean_inc_ref(v___y_3310_);
lean_inc(v___y_3314_);
lean_inc_ref(v___y_3308_);
lean_inc(v___y_3317_);
lean_inc_ref(v___y_3318_);
lean_inc(v___y_3316_);
lean_inc(v___y_3307_);
lean_inc_ref(v___y_3315_);
v___x_3335_ = lean_apply_12(v_run_x27_3323_, v___y_3315_, v___y_3307_, v___y_3316_, v___y_3318_, v___y_3317_, v___y_3308_, v___y_3314_, v___y_3310_, v___y_3311_, v___y_3312_, v___y_3309_, lean_box(0));
v___y_3156_ = v___y_3307_;
v___y_3157_ = v___y_3308_;
v___y_3158_ = v___y_3309_;
v___y_3159_ = v___y_3310_;
v___y_3160_ = v___y_3311_;
v___y_3161_ = v___y_3312_;
v___y_3162_ = v___y_3313_;
v___y_3163_ = v___y_3314_;
v___y_3164_ = v___y_3315_;
v___y_3165_ = v___y_3316_;
v___y_3166_ = v___y_3317_;
v___y_3167_ = v___y_3318_;
v___y_3168_ = v___x_3326_;
v___y_3169_ = v___x_3335_;
goto v___jp_3155_;
}
else
{
lean_inc_ref(v_run_x27_3323_);
v___y_3246_ = v___x_3330_;
v___y_3247_ = v___y_3307_;
v___y_3248_ = v___y_3308_;
v___y_3249_ = v___y_3309_;
v___y_3250_ = v_hasTrace_3325_;
v___y_3251_ = v___y_3311_;
v___y_3252_ = v___y_3310_;
v___y_3253_ = v___y_3313_;
v___y_3254_ = v___y_3312_;
v___y_3255_ = v_options_3321_;
v___y_3256_ = v___x_3332_;
v___y_3257_ = v___y_3314_;
v___y_3258_ = v___f_3328_;
v___y_3259_ = v_run_x27_3323_;
v___y_3260_ = v___y_3315_;
v___y_3261_ = v___x_3329_;
v___y_3262_ = v___y_3316_;
v___y_3263_ = v___y_3317_;
v___y_3264_ = v___y_3318_;
v___y_3265_ = v___x_3326_;
goto v___jp_3245_;
}
}
else
{
lean_inc_ref(v_run_x27_3323_);
v___y_3246_ = v___x_3330_;
v___y_3247_ = v___y_3307_;
v___y_3248_ = v___y_3308_;
v___y_3249_ = v___y_3309_;
v___y_3250_ = v_hasTrace_3325_;
v___y_3251_ = v___y_3311_;
v___y_3252_ = v___y_3310_;
v___y_3253_ = v___y_3313_;
v___y_3254_ = v___y_3312_;
v___y_3255_ = v_options_3321_;
v___y_3256_ = v___x_3332_;
v___y_3257_ = v___y_3314_;
v___y_3258_ = v___f_3328_;
v___y_3259_ = v_run_x27_3323_;
v___y_3260_ = v___y_3315_;
v___y_3261_ = v___x_3329_;
v___y_3262_ = v___y_3316_;
v___y_3263_ = v___y_3317_;
v___y_3264_ = v___y_3318_;
v___y_3265_ = v___x_3326_;
goto v___jp_3245_;
}
}
}
v___jp_3336_:
{
lean_object* v_config_3348_; uint8_t v_structures_3349_; 
v_config_3348_ = lean_ctor_get(v___y_3337_, 0);
v_structures_3349_ = lean_ctor_get_uint8(v_config_3348_, sizeof(void*)*3 + 5);
if (v_structures_3349_ == 0)
{
uint8_t v_enums_3350_; 
v_enums_3350_ = lean_ctor_get_uint8(v_config_3348_, sizeof(void*)*3 + 7);
if (v_enums_3350_ == 0)
{
v___y_3126_ = v_config_3348_;
v___y_3127_ = v___y_3337_;
v___y_3128_ = v___y_3338_;
v___y_3129_ = v___y_3339_;
v___y_3130_ = v___y_3340_;
v___y_3131_ = v___y_3341_;
v___y_3132_ = v___y_3342_;
v___y_3133_ = v___y_3343_;
v___y_3134_ = v___y_3344_;
v___y_3135_ = v___y_3345_;
v___y_3136_ = v___y_3346_;
v___y_3137_ = v___y_3347_;
goto v___jp_3125_;
}
else
{
v___y_3307_ = v___y_3338_;
v___y_3308_ = v___y_3342_;
v___y_3309_ = v___y_3347_;
v___y_3310_ = v___y_3344_;
v___y_3311_ = v___y_3345_;
v___y_3312_ = v___y_3346_;
v___y_3313_ = v_config_3348_;
v___y_3314_ = v___y_3343_;
v___y_3315_ = v___y_3337_;
v___y_3316_ = v___y_3339_;
v___y_3317_ = v___y_3341_;
v___y_3318_ = v___y_3340_;
goto v___jp_3306_;
}
}
else
{
v___y_3307_ = v___y_3338_;
v___y_3308_ = v___y_3342_;
v___y_3309_ = v___y_3347_;
v___y_3310_ = v___y_3344_;
v___y_3311_ = v___y_3345_;
v___y_3312_ = v___y_3346_;
v___y_3313_ = v_config_3348_;
v___y_3314_ = v___y_3343_;
v___y_3315_ = v___y_3337_;
v___y_3316_ = v___y_3339_;
v___y_3317_ = v___y_3341_;
v___y_3318_ = v___y_3340_;
goto v___jp_3306_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___boxed(lean_object* v_a_3368_, lean_object* v_a_3369_, lean_object* v_a_3370_, lean_object* v_a_3371_, lean_object* v_a_3372_, lean_object* v_a_3373_, lean_object* v_a_3374_, lean_object* v_a_3375_, lean_object* v_a_3376_, lean_object* v_a_3377_, lean_object* v_a_3378_, lean_object* v_a_3379_){
_start:
{
lean_object* v_res_3380_; 
v_res_3380_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline(v_a_3368_, v_a_3369_, v_a_3370_, v_a_3371_, v_a_3372_, v_a_3373_, v_a_3374_, v_a_3375_, v_a_3376_, v_a_3377_, v_a_3378_);
lean_dec(v_a_3378_);
lean_dec_ref(v_a_3377_);
lean_dec(v_a_3376_);
lean_dec_ref(v_a_3375_);
lean_dec(v_a_3374_);
lean_dec_ref(v_a_3373_);
lean_dec(v_a_3372_);
lean_dec_ref(v_a_3371_);
lean_dec(v_a_3370_);
lean_dec(v_a_3369_);
lean_dec_ref(v_a_3368_);
return v_res_3380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0(lean_object* v_____r_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_, lean_object* v___y_3390_, lean_object* v___y_3391_, lean_object* v___y_3392_){
_start:
{
lean_object* v___x_3394_; lean_object* v___x_3395_; 
v___x_3394_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___boxed), 12, 0);
v___x_3395_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg(v___x_3394_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_, v___y_3386_, v___y_3387_, v___y_3388_, v___y_3389_, v___y_3390_, v___y_3391_, v___y_3392_);
return v___x_3395_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0___boxed(lean_object* v_____r_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_){
_start:
{
lean_object* v_res_3409_; 
v_res_3409_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0(v_____r_3396_, v___y_3397_, v___y_3398_, v___y_3399_, v___y_3400_, v___y_3401_, v___y_3402_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
lean_dec(v___y_3407_);
lean_dec_ref(v___y_3406_);
lean_dec(v___y_3405_);
lean_dec_ref(v___y_3404_);
lean_dec(v___y_3403_);
lean_dec_ref(v___y_3402_);
lean_dec(v___y_3401_);
lean_dec_ref(v___y_3400_);
lean_dec(v___y_3399_);
lean_dec(v___y_3398_);
lean_dec_ref(v___y_3397_);
return v_res_3409_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(lean_object* v_hyps_x3f_3410_, lean_object* v___f_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_, lean_object* v___y_3421_, lean_object* v___y_3422_){
_start:
{
if (lean_obj_tag(v_hyps_x3f_3410_) == 1)
{
lean_object* v_val_3424_; lean_object* v___x_3425_; lean_object* v_caches_3426_; lean_object* v_typeAnalysis_3427_; lean_object* v_target_3428_; uint8_t v_didChange_3429_; lean_object* v_eprBvProblem_3430_; lean_object* v___x_3432_; uint8_t v_isShared_3433_; uint8_t v_isSharedCheck_3440_; 
v_val_3424_ = lean_ctor_get(v_hyps_x3f_3410_, 0);
v___x_3425_ = lean_st_ref_take(v___y_3413_);
v_caches_3426_ = lean_ctor_get(v___x_3425_, 0);
v_typeAnalysis_3427_ = lean_ctor_get(v___x_3425_, 1);
v_target_3428_ = lean_ctor_get(v___x_3425_, 2);
v_didChange_3429_ = lean_ctor_get_uint8(v___x_3425_, sizeof(void*)*5);
v_eprBvProblem_3430_ = lean_ctor_get(v___x_3425_, 4);
v_isSharedCheck_3440_ = !lean_is_exclusive(v___x_3425_);
if (v_isSharedCheck_3440_ == 0)
{
lean_object* v_unused_3441_; 
v_unused_3441_ = lean_ctor_get(v___x_3425_, 3);
lean_dec(v_unused_3441_);
v___x_3432_ = v___x_3425_;
v_isShared_3433_ = v_isSharedCheck_3440_;
goto v_resetjp_3431_;
}
else
{
lean_inc(v_eprBvProblem_3430_);
lean_inc(v_target_3428_);
lean_inc(v_typeAnalysis_3427_);
lean_inc(v_caches_3426_);
lean_dec(v___x_3425_);
v___x_3432_ = lean_box(0);
v_isShared_3433_ = v_isSharedCheck_3440_;
goto v_resetjp_3431_;
}
v_resetjp_3431_:
{
lean_object* v___x_3434_; lean_object* v___x_3436_; 
v___x_3434_ = lean_box(0);
lean_inc(v_val_3424_);
if (v_isShared_3433_ == 0)
{
lean_ctor_set(v___x_3432_, 3, v_val_3424_);
v___x_3436_ = v___x_3432_;
goto v_reusejp_3435_;
}
else
{
lean_object* v_reuseFailAlloc_3439_; 
v_reuseFailAlloc_3439_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3439_, 0, v_caches_3426_);
lean_ctor_set(v_reuseFailAlloc_3439_, 1, v_typeAnalysis_3427_);
lean_ctor_set(v_reuseFailAlloc_3439_, 2, v_target_3428_);
lean_ctor_set(v_reuseFailAlloc_3439_, 3, v_val_3424_);
lean_ctor_set(v_reuseFailAlloc_3439_, 4, v_eprBvProblem_3430_);
lean_ctor_set_uint8(v_reuseFailAlloc_3439_, sizeof(void*)*5, v_didChange_3429_);
v___x_3436_ = v_reuseFailAlloc_3439_;
goto v_reusejp_3435_;
}
v_reusejp_3435_:
{
lean_object* v___x_3437_; lean_object* v___x_3438_; 
v___x_3437_ = lean_st_ref_put(v___y_3413_, v___x_3436_);
lean_inc(v___y_3422_);
lean_inc_ref(v___y_3421_);
lean_inc(v___y_3420_);
lean_inc_ref(v___y_3419_);
lean_inc(v___y_3418_);
lean_inc_ref(v___y_3417_);
lean_inc(v___y_3416_);
lean_inc_ref(v___y_3415_);
lean_inc(v___y_3414_);
lean_inc(v___y_3413_);
lean_inc_ref(v___y_3412_);
v___x_3438_ = lean_apply_13(v___f_3411_, v___x_3434_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_, v___y_3419_, v___y_3420_, v___y_3421_, v___y_3422_, lean_box(0));
return v___x_3438_;
}
}
}
else
{
lean_object* v___x_3442_; 
v___x_3442_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps(v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_, v___y_3419_, v___y_3420_, v___y_3421_, v___y_3422_);
if (lean_obj_tag(v___x_3442_) == 0)
{
lean_object* v_a_3443_; uint8_t v___x_3444_; 
v_a_3443_ = lean_ctor_get(v___x_3442_, 0);
v___x_3444_ = lean_unbox(v_a_3443_);
if (v___x_3444_ == 0)
{
lean_object* v___x_3445_; lean_object* v___x_3446_; 
lean_dec_ref_known(v___x_3442_, 1);
v___x_3445_ = lean_box(0);
lean_inc(v___y_3422_);
lean_inc_ref(v___y_3421_);
lean_inc(v___y_3420_);
lean_inc_ref(v___y_3419_);
lean_inc(v___y_3418_);
lean_inc_ref(v___y_3417_);
lean_inc(v___y_3416_);
lean_inc_ref(v___y_3415_);
lean_inc(v___y_3414_);
lean_inc(v___y_3413_);
lean_inc_ref(v___y_3412_);
v___x_3446_ = lean_apply_13(v___f_3411_, v___x_3445_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_, v___y_3419_, v___y_3420_, v___y_3421_, v___y_3422_, lean_box(0));
return v___x_3446_;
}
else
{
lean_dec_ref(v___f_3411_);
return v___x_3442_;
}
}
else
{
lean_dec_ref(v___f_3411_);
return v___x_3442_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1___boxed(lean_object* v_hyps_x3f_3447_, lean_object* v___f_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_){
_start:
{
lean_object* v_res_3461_; 
v_res_3461_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3447_, v___f_3448_, v___y_3449_, v___y_3450_, v___y_3451_, v___y_3452_, v___y_3453_, v___y_3454_, v___y_3455_, v___y_3456_, v___y_3457_, v___y_3458_, v___y_3459_);
lean_dec(v___y_3459_);
lean_dec_ref(v___y_3458_);
lean_dec(v___y_3457_);
lean_dec_ref(v___y_3456_);
lean_dec(v___y_3455_);
lean_dec_ref(v___y_3454_);
lean_dec(v___y_3453_);
lean_dec_ref(v___y_3452_);
lean_dec(v___y_3451_);
lean_dec(v___y_3450_);
lean_dec_ref(v___y_3449_);
lean_dec(v_hyps_x3f_3447_);
return v_res_3461_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2(void){
_start:
{
lean_object* v___x_3465_; lean_object* v___x_3466_; 
v___x_3465_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__1));
v___x_3466_ = l_Lean_MessageData_ofFormat(v___x_3465_);
return v___x_3466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2(lean_object* v_x_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_, lean_object* v___y_3472_, lean_object* v___y_3473_, lean_object* v___y_3474_, lean_object* v___y_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_){
_start:
{
lean_object* v___x_3480_; lean_object* v___x_3481_; 
v___x_3480_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2);
v___x_3481_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3481_, 0, v___x_3480_);
return v___x_3481_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___boxed(lean_object* v_x_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_){
_start:
{
lean_object* v_res_3495_; 
v_res_3495_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2(v_x_3482_, v___y_3483_, v___y_3484_, v___y_3485_, v___y_3486_, v___y_3487_, v___y_3488_, v___y_3489_, v___y_3490_, v___y_3491_, v___y_3492_, v___y_3493_);
lean_dec(v___y_3493_);
lean_dec_ref(v___y_3492_);
lean_dec(v___y_3491_);
lean_dec_ref(v___y_3490_);
lean_dec(v___y_3489_);
lean_dec_ref(v___y_3488_);
lean_dec(v___y_3487_);
lean_dec_ref(v___y_3486_);
lean_dec(v___y_3485_);
lean_dec(v___y_3484_);
lean_dec_ref(v___y_3483_);
lean_dec_ref(v_x_3482_);
return v_res_3495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(lean_object* v_hyps_x3f_3498_, lean_object* v_a_3499_, lean_object* v_a_3500_, lean_object* v_a_3501_, lean_object* v_a_3502_, lean_object* v_a_3503_, lean_object* v_a_3504_, lean_object* v_a_3505_, lean_object* v_a_3506_, lean_object* v_a_3507_, lean_object* v_a_3508_, lean_object* v_a_3509_){
_start:
{
lean_object* v_toCold_3511_; lean_object* v_options_3512_; lean_object* v_inheritedTraceOptions_3513_; uint8_t v_hasTrace_3514_; lean_object* v___f_3515_; 
v_toCold_3511_ = lean_ctor_get(v_a_3508_, 0);
v_options_3512_ = lean_ctor_get(v_toCold_3511_, 2);
v_inheritedTraceOptions_3513_ = lean_ctor_get(v_toCold_3511_, 11);
v_hasTrace_3514_ = lean_ctor_get_uint8(v_options_3512_, sizeof(void*)*1);
v___f_3515_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__0));
if (v_hasTrace_3514_ == 0)
{
lean_object* v___x_3516_; 
v___x_3516_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3498_, v___f_3515_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_, v_a_3503_, v_a_3504_, v_a_3505_, v_a_3506_, v_a_3507_, v_a_3508_, v_a_3509_);
return v___x_3516_;
}
else
{
lean_object* v___f_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; uint8_t v___x_3521_; lean_object* v___y_3523_; lean_object* v___y_3524_; lean_object* v_a_3525_; lean_object* v___y_3538_; lean_object* v___y_3539_; lean_object* v_a_3540_; 
v___f_3517_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__1));
v___x_3518_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_3519_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_3520_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_3521_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3513_, v_options_3512_, v___x_3520_);
if (v___x_3521_ == 0)
{
lean_object* v___x_3590_; uint8_t v___x_3591_; 
v___x_3590_ = l_Lean_trace_profiler;
v___x_3591_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_3512_, v___x_3590_);
if (v___x_3591_ == 0)
{
lean_object* v___x_3592_; 
v___x_3592_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3498_, v___f_3515_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_, v_a_3503_, v_a_3504_, v_a_3505_, v_a_3506_, v_a_3507_, v_a_3508_, v_a_3509_);
return v___x_3592_;
}
else
{
goto v___jp_3549_;
}
}
else
{
goto v___jp_3549_;
}
v___jp_3522_:
{
lean_object* v___x_3526_; double v___x_3527_; double v___x_3528_; double v___x_3529_; double v___x_3530_; double v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; 
v___x_3526_ = lean_io_mono_nanos_now();
v___x_3527_ = lean_float_of_nat(v___y_3524_);
lean_dec(v___y_3524_);
v___x_3528_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1);
v___x_3529_ = lean_float_div(v___x_3527_, v___x_3528_);
v___x_3530_ = lean_float_of_nat(v___x_3526_);
lean_dec(v___x_3526_);
v___x_3531_ = lean_float_div(v___x_3530_, v___x_3528_);
v___x_3532_ = lean_box_float(v___x_3529_);
v___x_3533_ = lean_box_float(v___x_3531_);
v___x_3534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3534_, 0, v___x_3532_);
lean_ctor_set(v___x_3534_, 1, v___x_3533_);
v___x_3535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3535_, 0, v_a_3525_);
lean_ctor_set(v___x_3535_, 1, v___x_3534_);
v___x_3536_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___x_3518_, v_hasTrace_3514_, v___x_3519_, v_options_3512_, v___x_3521_, v___y_3523_, v___f_3517_, v___x_3535_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_, v_a_3503_, v_a_3504_, v_a_3505_, v_a_3506_, v_a_3507_, v_a_3508_, v_a_3509_);
return v___x_3536_;
}
v___jp_3537_:
{
lean_object* v___x_3541_; double v___x_3542_; double v___x_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v___x_3546_; lean_object* v___x_3547_; lean_object* v___x_3548_; 
v___x_3541_ = lean_io_get_num_heartbeats();
v___x_3542_ = lean_float_of_nat(v___y_3538_);
lean_dec(v___y_3538_);
v___x_3543_ = lean_float_of_nat(v___x_3541_);
lean_dec(v___x_3541_);
v___x_3544_ = lean_box_float(v___x_3542_);
v___x_3545_ = lean_box_float(v___x_3543_);
v___x_3546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3546_, 0, v___x_3544_);
lean_ctor_set(v___x_3546_, 1, v___x_3545_);
v___x_3547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3547_, 0, v_a_3540_);
lean_ctor_set(v___x_3547_, 1, v___x_3546_);
v___x_3548_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___x_3518_, v_hasTrace_3514_, v___x_3519_, v_options_3512_, v___x_3521_, v___y_3539_, v___f_3517_, v___x_3547_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_, v_a_3503_, v_a_3504_, v_a_3505_, v_a_3506_, v_a_3507_, v_a_3508_, v_a_3509_);
return v___x_3548_;
}
v___jp_3549_:
{
lean_object* v___x_3550_; lean_object* v_a_3551_; lean_object* v___x_3552_; uint8_t v___x_3553_; 
v___x_3550_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v_a_3509_);
v_a_3551_ = lean_ctor_get(v___x_3550_, 0);
lean_inc(v_a_3551_);
lean_dec_ref(v___x_3550_);
v___x_3552_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3553_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_3512_, v___x_3552_);
if (v___x_3553_ == 0)
{
lean_object* v___x_3554_; lean_object* v___x_3555_; 
v___x_3554_ = lean_io_mono_nanos_now();
v___x_3555_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3498_, v___f_3515_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_, v_a_3503_, v_a_3504_, v_a_3505_, v_a_3506_, v_a_3507_, v_a_3508_, v_a_3509_);
if (lean_obj_tag(v___x_3555_) == 0)
{
lean_object* v_a_3556_; lean_object* v___x_3558_; uint8_t v_isShared_3559_; uint8_t v_isSharedCheck_3563_; 
v_a_3556_ = lean_ctor_get(v___x_3555_, 0);
v_isSharedCheck_3563_ = !lean_is_exclusive(v___x_3555_);
if (v_isSharedCheck_3563_ == 0)
{
v___x_3558_ = v___x_3555_;
v_isShared_3559_ = v_isSharedCheck_3563_;
goto v_resetjp_3557_;
}
else
{
lean_inc(v_a_3556_);
lean_dec(v___x_3555_);
v___x_3558_ = lean_box(0);
v_isShared_3559_ = v_isSharedCheck_3563_;
goto v_resetjp_3557_;
}
v_resetjp_3557_:
{
lean_object* v___x_3561_; 
if (v_isShared_3559_ == 0)
{
lean_ctor_set_tag(v___x_3558_, 1);
v___x_3561_ = v___x_3558_;
goto v_reusejp_3560_;
}
else
{
lean_object* v_reuseFailAlloc_3562_; 
v_reuseFailAlloc_3562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3562_, 0, v_a_3556_);
v___x_3561_ = v_reuseFailAlloc_3562_;
goto v_reusejp_3560_;
}
v_reusejp_3560_:
{
v___y_3523_ = v_a_3551_;
v___y_3524_ = v___x_3554_;
v_a_3525_ = v___x_3561_;
goto v___jp_3522_;
}
}
}
else
{
lean_object* v_a_3564_; lean_object* v___x_3566_; uint8_t v_isShared_3567_; uint8_t v_isSharedCheck_3571_; 
v_a_3564_ = lean_ctor_get(v___x_3555_, 0);
v_isSharedCheck_3571_ = !lean_is_exclusive(v___x_3555_);
if (v_isSharedCheck_3571_ == 0)
{
v___x_3566_ = v___x_3555_;
v_isShared_3567_ = v_isSharedCheck_3571_;
goto v_resetjp_3565_;
}
else
{
lean_inc(v_a_3564_);
lean_dec(v___x_3555_);
v___x_3566_ = lean_box(0);
v_isShared_3567_ = v_isSharedCheck_3571_;
goto v_resetjp_3565_;
}
v_resetjp_3565_:
{
lean_object* v___x_3569_; 
if (v_isShared_3567_ == 0)
{
lean_ctor_set_tag(v___x_3566_, 0);
v___x_3569_ = v___x_3566_;
goto v_reusejp_3568_;
}
else
{
lean_object* v_reuseFailAlloc_3570_; 
v_reuseFailAlloc_3570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3570_, 0, v_a_3564_);
v___x_3569_ = v_reuseFailAlloc_3570_;
goto v_reusejp_3568_;
}
v_reusejp_3568_:
{
v___y_3523_ = v_a_3551_;
v___y_3524_ = v___x_3554_;
v_a_3525_ = v___x_3569_;
goto v___jp_3522_;
}
}
}
}
else
{
lean_object* v___x_3572_; lean_object* v___x_3573_; 
v___x_3572_ = lean_io_get_num_heartbeats();
v___x_3573_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3498_, v___f_3515_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_, v_a_3503_, v_a_3504_, v_a_3505_, v_a_3506_, v_a_3507_, v_a_3508_, v_a_3509_);
if (lean_obj_tag(v___x_3573_) == 0)
{
lean_object* v_a_3574_; lean_object* v___x_3576_; uint8_t v_isShared_3577_; uint8_t v_isSharedCheck_3581_; 
v_a_3574_ = lean_ctor_get(v___x_3573_, 0);
v_isSharedCheck_3581_ = !lean_is_exclusive(v___x_3573_);
if (v_isSharedCheck_3581_ == 0)
{
v___x_3576_ = v___x_3573_;
v_isShared_3577_ = v_isSharedCheck_3581_;
goto v_resetjp_3575_;
}
else
{
lean_inc(v_a_3574_);
lean_dec(v___x_3573_);
v___x_3576_ = lean_box(0);
v_isShared_3577_ = v_isSharedCheck_3581_;
goto v_resetjp_3575_;
}
v_resetjp_3575_:
{
lean_object* v___x_3579_; 
if (v_isShared_3577_ == 0)
{
lean_ctor_set_tag(v___x_3576_, 1);
v___x_3579_ = v___x_3576_;
goto v_reusejp_3578_;
}
else
{
lean_object* v_reuseFailAlloc_3580_; 
v_reuseFailAlloc_3580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3580_, 0, v_a_3574_);
v___x_3579_ = v_reuseFailAlloc_3580_;
goto v_reusejp_3578_;
}
v_reusejp_3578_:
{
v___y_3538_ = v___x_3572_;
v___y_3539_ = v_a_3551_;
v_a_3540_ = v___x_3579_;
goto v___jp_3537_;
}
}
}
else
{
lean_object* v_a_3582_; lean_object* v___x_3584_; uint8_t v_isShared_3585_; uint8_t v_isSharedCheck_3589_; 
v_a_3582_ = lean_ctor_get(v___x_3573_, 0);
v_isSharedCheck_3589_ = !lean_is_exclusive(v___x_3573_);
if (v_isSharedCheck_3589_ == 0)
{
v___x_3584_ = v___x_3573_;
v_isShared_3585_ = v_isSharedCheck_3589_;
goto v_resetjp_3583_;
}
else
{
lean_inc(v_a_3582_);
lean_dec(v___x_3573_);
v___x_3584_ = lean_box(0);
v_isShared_3585_ = v_isSharedCheck_3589_;
goto v_resetjp_3583_;
}
v_resetjp_3583_:
{
lean_object* v___x_3587_; 
if (v_isShared_3585_ == 0)
{
lean_ctor_set_tag(v___x_3584_, 0);
v___x_3587_ = v___x_3584_;
goto v_reusejp_3586_;
}
else
{
lean_object* v_reuseFailAlloc_3588_; 
v_reuseFailAlloc_3588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3588_, 0, v_a_3582_);
v___x_3587_ = v_reuseFailAlloc_3588_;
goto v_reusejp_3586_;
}
v_reusejp_3586_:
{
v___y_3538_ = v___x_3572_;
v___y_3539_ = v_a_3551_;
v_a_3540_ = v___x_3587_;
goto v___jp_3537_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___boxed(lean_object* v_hyps_x3f_3593_, lean_object* v_a_3594_, lean_object* v_a_3595_, lean_object* v_a_3596_, lean_object* v_a_3597_, lean_object* v_a_3598_, lean_object* v_a_3599_, lean_object* v_a_3600_, lean_object* v_a_3601_, lean_object* v_a_3602_, lean_object* v_a_3603_, lean_object* v_a_3604_, lean_object* v_a_3605_){
_start:
{
lean_object* v_res_3606_; 
v_res_3606_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(v_hyps_x3f_3593_, v_a_3594_, v_a_3595_, v_a_3596_, v_a_3597_, v_a_3598_, v_a_3599_, v_a_3600_, v_a_3601_, v_a_3602_, v_a_3603_, v_a_3604_);
lean_dec(v_a_3604_);
lean_dec_ref(v_a_3603_);
lean_dec(v_a_3602_);
lean_dec_ref(v_a_3601_);
lean_dec(v_a_3600_);
lean_dec_ref(v_a_3599_);
lean_dec(v_a_3598_);
lean_dec_ref(v_a_3597_);
lean_dec(v_a_3596_);
lean_dec(v_a_3595_);
lean_dec_ref(v_a_3594_);
lean_dec(v_hyps_x3f_3593_);
return v_res_3606_;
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
