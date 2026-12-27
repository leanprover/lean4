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
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1_value;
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
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___boxed(lean_object**);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1_value;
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
if (lean_ptr_tag(v___x_100_) == 0)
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
if (lean_ptr_tag(v___x_169_) == 0)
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
if (lean_ptr_tag(v___x_213_) == 0)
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
if (lean_ptr_tag(v_target_330_) == 2)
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
if (lean_ptr_tag(v___x_337_) == 0)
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
if (lean_ptr_tag(v___x_269_) == 0)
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
if (lean_ptr_tag(v_target_280_) == 2)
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
if (lean_ptr_tag(v___x_287_) == 0)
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
lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___f_502_; lean_object* v___x_16488__overap_503_; lean_object* v___x_504_; 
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
v___x_16488__overap_503_ = lean_panic_fn_borrowed(v___f_502_, v_msg_432_);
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
v___x_504_ = lean_apply_12(v___x_16488__overap_503_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_, v___y_438_, v___y_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_, lean_box(0));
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
if (lean_ptr_tag(v___x_581_) == 0)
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
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(lean_object* v_cls_678_, lean_object* v_msg_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_){
_start:
{
lean_object* v_ref_685_; lean_object* v___x_686_; lean_object* v_a_687_; lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_732_; 
v_ref_685_ = lean_ctor_get(v___y_682_, 2);
v___x_686_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1_spec__1(v_msg_679_, v___y_680_, v___y_681_, v___y_682_, v___y_683_);
v_a_687_ = lean_ctor_get(v___x_686_, 0);
v_isSharedCheck_732_ = !lean_is_exclusive(v___x_686_);
if (v_isSharedCheck_732_ == 0)
{
v___x_689_ = v___x_686_;
v_isShared_690_ = v_isSharedCheck_732_;
goto v_resetjp_688_;
}
else
{
lean_inc(v_a_687_);
lean_dec(v___x_686_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_732_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v___x_691_; lean_object* v_traceState_692_; lean_object* v_env_693_; lean_object* v_nextMacroScope_694_; lean_object* v_ngen_695_; lean_object* v_auxDeclNGen_696_; lean_object* v_cache_697_; lean_object* v_recordedDeps_698_; lean_object* v_messages_699_; lean_object* v_infoState_700_; lean_object* v_snapshotTasks_701_; lean_object* v___x_703_; uint8_t v_isShared_704_; uint8_t v_isSharedCheck_731_; 
v___x_691_ = lean_st_ref_take(v___y_683_);
v_traceState_692_ = lean_ctor_get(v___x_691_, 4);
v_env_693_ = lean_ctor_get(v___x_691_, 0);
v_nextMacroScope_694_ = lean_ctor_get(v___x_691_, 1);
v_ngen_695_ = lean_ctor_get(v___x_691_, 2);
v_auxDeclNGen_696_ = lean_ctor_get(v___x_691_, 3);
v_cache_697_ = lean_ctor_get(v___x_691_, 5);
v_recordedDeps_698_ = lean_ctor_get(v___x_691_, 6);
v_messages_699_ = lean_ctor_get(v___x_691_, 7);
v_infoState_700_ = lean_ctor_get(v___x_691_, 8);
v_snapshotTasks_701_ = lean_ctor_get(v___x_691_, 9);
v_isSharedCheck_731_ = !lean_is_exclusive(v___x_691_);
if (v_isSharedCheck_731_ == 0)
{
v___x_703_ = v___x_691_;
v_isShared_704_ = v_isSharedCheck_731_;
goto v_resetjp_702_;
}
else
{
lean_inc(v_snapshotTasks_701_);
lean_inc(v_infoState_700_);
lean_inc(v_messages_699_);
lean_inc(v_recordedDeps_698_);
lean_inc(v_cache_697_);
lean_inc(v_traceState_692_);
lean_inc(v_auxDeclNGen_696_);
lean_inc(v_ngen_695_);
lean_inc(v_nextMacroScope_694_);
lean_inc(v_env_693_);
lean_dec(v___x_691_);
v___x_703_ = lean_box(0);
v_isShared_704_ = v_isSharedCheck_731_;
goto v_resetjp_702_;
}
v_resetjp_702_:
{
uint64_t v_tid_705_; lean_object* v_traces_706_; lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_730_; 
v_tid_705_ = lean_ctor_get_uint64(v_traceState_692_, sizeof(void*)*1);
v_traces_706_ = lean_ctor_get(v_traceState_692_, 0);
v_isSharedCheck_730_ = !lean_is_exclusive(v_traceState_692_);
if (v_isSharedCheck_730_ == 0)
{
v___x_708_ = v_traceState_692_;
v_isShared_709_ = v_isSharedCheck_730_;
goto v_resetjp_707_;
}
else
{
lean_inc(v_traces_706_);
lean_dec(v_traceState_692_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_730_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
lean_object* v___x_710_; lean_object* v___x_711_; double v___x_712_; uint8_t v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_721_; 
v___x_710_ = lean_box(0);
v___x_711_ = lean_box(0);
v___x_712_ = lean_float_of_bits(0ULL);
v___x_713_ = 0;
v___x_714_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_715_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_715_, 0, v_cls_678_);
lean_ctor_set(v___x_715_, 1, v___x_711_);
lean_ctor_set(v___x_715_, 2, v___x_714_);
lean_ctor_set_float(v___x_715_, sizeof(void*)*3, v___x_712_);
lean_ctor_set_float(v___x_715_, sizeof(void*)*3 + 8, v___x_712_);
lean_ctor_set_uint8(v___x_715_, sizeof(void*)*3 + 16, v___x_713_);
v___x_716_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__1));
v___x_717_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_717_, 0, v___x_715_);
lean_ctor_set(v___x_717_, 1, v_a_687_);
lean_ctor_set(v___x_717_, 2, v___x_716_);
lean_inc(v_ref_685_);
v___x_718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_718_, 0, v_ref_685_);
lean_ctor_set(v___x_718_, 1, v___x_717_);
v___x_719_ = l_Lean_PersistentArray_push___redArg(v_traces_706_, v___x_718_);
if (v_isShared_709_ == 0)
{
lean_ctor_set(v___x_708_, 0, v___x_719_);
v___x_721_ = v___x_708_;
goto v_reusejp_720_;
}
else
{
lean_object* v_reuseFailAlloc_729_; 
v_reuseFailAlloc_729_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_729_, 0, v___x_719_);
lean_ctor_set_uint64(v_reuseFailAlloc_729_, sizeof(void*)*1, v_tid_705_);
v___x_721_ = v_reuseFailAlloc_729_;
goto v_reusejp_720_;
}
v_reusejp_720_:
{
lean_object* v___x_723_; 
if (v_isShared_704_ == 0)
{
lean_ctor_set(v___x_703_, 4, v___x_721_);
v___x_723_ = v___x_703_;
goto v_reusejp_722_;
}
else
{
lean_object* v_reuseFailAlloc_728_; 
v_reuseFailAlloc_728_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_728_, 0, v_env_693_);
lean_ctor_set(v_reuseFailAlloc_728_, 1, v_nextMacroScope_694_);
lean_ctor_set(v_reuseFailAlloc_728_, 2, v_ngen_695_);
lean_ctor_set(v_reuseFailAlloc_728_, 3, v_auxDeclNGen_696_);
lean_ctor_set(v_reuseFailAlloc_728_, 4, v___x_721_);
lean_ctor_set(v_reuseFailAlloc_728_, 5, v_cache_697_);
lean_ctor_set(v_reuseFailAlloc_728_, 6, v_recordedDeps_698_);
lean_ctor_set(v_reuseFailAlloc_728_, 7, v_messages_699_);
lean_ctor_set(v_reuseFailAlloc_728_, 8, v_infoState_700_);
lean_ctor_set(v_reuseFailAlloc_728_, 9, v_snapshotTasks_701_);
v___x_723_ = v_reuseFailAlloc_728_;
goto v_reusejp_722_;
}
v_reusejp_722_:
{
lean_object* v___x_724_; lean_object* v___x_726_; 
v___x_724_ = lean_st_ref_put(v___y_683_, v___x_723_);
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 0, v___x_710_);
v___x_726_ = v___x_689_;
goto v_reusejp_725_;
}
else
{
lean_object* v_reuseFailAlloc_727_; 
v_reuseFailAlloc_727_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_727_, 0, v___x_710_);
v___x_726_ = v_reuseFailAlloc_727_;
goto v_reusejp_725_;
}
v_reusejp_725_:
{
return v___x_726_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___boxed(lean_object* v_cls_733_, lean_object* v_msg_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_){
_start:
{
lean_object* v_res_740_; 
v_res_740_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(v_cls_733_, v_msg_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_);
lean_dec(v___y_738_);
lean_dec_ref(v___y_737_);
lean_dec(v___y_736_);
lean_dec_ref(v___y_735_);
return v_res_740_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__3(void){
_start:
{
lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; 
v___x_744_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__2));
v___x_745_ = lean_unsigned_to_nat(6u);
v___x_746_ = lean_unsigned_to_nat(103u);
v___x_747_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__1));
v___x_748_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__0));
v___x_749_ = l_mkPanicMessageWithDecl(v___x_748_, v___x_747_, v___x_746_, v___x_745_, v___x_744_);
return v___x_749_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11(void){
_start:
{
lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; 
v___x_762_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8));
v___x_763_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__10));
v___x_764_ = l_Lean_Name_append(v___x_763_, v___x_762_);
return v___x_764_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__13(void){
_start:
{
lean_object* v___x_766_; lean_object* v___x_767_; 
v___x_766_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__12));
v___x_767_ = l_Lean_stringToMessageData(v___x_766_);
return v___x_767_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__17(void){
_start:
{
lean_object* v___x_773_; lean_object* v___x_774_; 
v___x_773_ = lean_unsigned_to_nat(0u);
v___x_774_ = l_Lean_Level_ofNat(v___x_773_);
return v___x_774_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__18(void){
_start:
{
lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; 
v___x_775_ = lean_box(0);
v___x_776_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__17, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__17_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__17);
v___x_777_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_777_, 0, v___x_776_);
lean_ctor_set(v___x_777_, 1, v___x_775_);
return v___x_777_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__19(void){
_start:
{
lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; 
v___x_778_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__18, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__18_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__18);
v___x_779_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__16));
v___x_780_ = l_Lean_mkConst(v___x_779_, v___x_778_);
return v___x_780_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0(lean_object* v___x_781_, lean_object* v_rewrite_782_, lean_object* v_name_783_, lean_object* v_source_784_, lean_object* v_boundSorts_785_, lean_object* v_introductionTemplates_786_, lean_object* v_value_787_, lean_object* v_xs_788_, lean_object* v_body_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_){
_start:
{
lean_object* v___x_802_; uint8_t v___x_803_; 
v___x_802_ = lean_array_get_size(v_xs_788_);
v___x_803_ = lean_nat_dec_eq(v___x_802_, v___x_781_);
if (v___x_803_ == 0)
{
lean_object* v___x_804_; lean_object* v___x_805_; 
lean_dec_ref(v_body_789_);
lean_dec_ref(v_xs_788_);
lean_dec_ref(v_value_787_);
lean_dec_ref(v_introductionTemplates_786_);
lean_dec_ref(v_boundSorts_785_);
lean_dec(v_source_784_);
lean_dec(v_name_783_);
lean_dec_ref(v_rewrite_782_);
v___x_804_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__3, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__3);
v___x_805_ = l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__0(v___x_804_, v___y_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_);
return v___x_805_;
}
else
{
lean_object* v___x_806_; 
v___x_806_ = l_Lean_Meta_Sym_shareCommon(v_body_789_, v___y_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_);
if (lean_ptr_tag(v___x_806_) == 0)
{
lean_object* v_a_807_; lean_object* v___x_808_; 
v_a_807_ = lean_ctor_get(v___x_806_, 0);
lean_inc(v_a_807_);
lean_dec_ref_known(v___x_806_, 1);
lean_inc(v___y_800_);
lean_inc_ref(v___y_799_);
lean_inc(v___y_798_);
lean_inc_ref(v___y_797_);
lean_inc(v___y_796_);
lean_inc_ref(v___y_795_);
lean_inc(v___y_794_);
lean_inc_ref(v___y_793_);
lean_inc(v___y_792_);
lean_inc(v___y_791_);
lean_inc_ref(v___y_790_);
v___x_808_ = lean_apply_13(v_rewrite_782_, v_a_807_, v___y_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, lean_box(0));
if (lean_ptr_tag(v___x_808_) == 0)
{
lean_object* v_a_809_; lean_object* v___x_811_; uint8_t v_isShared_812_; uint8_t v_isSharedCheck_881_; 
v_a_809_ = lean_ctor_get(v___x_808_, 0);
v_isSharedCheck_881_ = !lean_is_exclusive(v___x_808_);
if (v_isSharedCheck_881_ == 0)
{
v___x_811_ = v___x_808_;
v_isShared_812_ = v_isSharedCheck_881_;
goto v_resetjp_810_;
}
else
{
lean_inc(v_a_809_);
lean_dec(v___x_808_);
v___x_811_ = lean_box(0);
v_isShared_812_ = v_isSharedCheck_881_;
goto v_resetjp_810_;
}
v_resetjp_810_:
{
lean_object* v_type_813_; lean_object* v_type_x27_814_; lean_object* v_proof_x3f_815_; uint8_t v___x_816_; 
v_type_813_ = lean_ctor_get(v_a_809_, 0);
lean_inc_ref(v_type_813_);
v_type_x27_814_ = lean_ctor_get(v_a_809_, 1);
lean_inc_ref(v_type_x27_814_);
v_proof_x3f_815_ = lean_ctor_get(v_a_809_, 2);
lean_inc(v_proof_x3f_815_);
lean_dec(v_a_809_);
v___x_816_ = l_Lean_Expr_isTrue(v_type_x27_814_);
if (v___x_816_ == 0)
{
lean_object* v___x_817_; 
lean_del_object(v___x_811_);
lean_inc_ref(v_type_x27_814_);
lean_inc_ref(v_xs_788_);
v___x_817_ = l_Lean_Meta_Sym_mkForallFVarsS(v_xs_788_, v_type_x27_814_, v___y_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_);
if (lean_ptr_tag(v___x_817_) == 0)
{
lean_object* v_a_818_; lean_object* v___x_820_; uint8_t v_isShared_821_; uint8_t v_isSharedCheck_868_; 
v_a_818_ = lean_ctor_get(v___x_817_, 0);
v_isSharedCheck_868_ = !lean_is_exclusive(v___x_817_);
if (v_isSharedCheck_868_ == 0)
{
v___x_820_ = v___x_817_;
v_isShared_821_ = v_isSharedCheck_868_;
goto v_resetjp_819_;
}
else
{
lean_inc(v_a_818_);
lean_dec(v___x_817_);
v___x_820_ = lean_box(0);
v_isShared_821_ = v_isSharedCheck_868_;
goto v_resetjp_819_;
}
v_resetjp_819_:
{
lean_object* v___y_823_; lean_object* v___y_832_; lean_object* v___x_864_; 
v___x_864_ = l_Lean_mkAppN(v_value_787_, v_xs_788_);
if (!lean_is_scalar(v_proof_x3f_815_))
{
lean_object* v_val_865_; lean_object* v___x_866_; lean_object* v___x_867_; 
v_val_865_ = lean_ctor_get(v_proof_x3f_815_, 0);
lean_inc(v_val_865_);
lean_dec_ref_known(v_proof_x3f_815_, 1);
v___x_866_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__19, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__19_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__19);
v___x_867_ = l_Lean_mkApp4(v___x_866_, v_type_813_, v_type_x27_814_, v_val_865_, v___x_864_);
v___y_832_ = v___x_867_;
goto v___jp_831_;
}
else
{
lean_dec_ref(v_type_x27_814_);
lean_dec_ref(v_type_813_);
v___y_832_ = v___x_864_;
goto v___jp_831_;
}
v___jp_822_:
{
lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_829_; 
v___x_824_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_824_, 0, v_name_783_);
lean_ctor_set(v___x_824_, 1, v_a_818_);
lean_ctor_set(v___x_824_, 2, v___y_823_);
lean_ctor_set(v___x_824_, 3, v_source_784_);
v___x_825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_825_, 0, v___x_824_);
lean_ctor_set(v___x_825_, 1, v_boundSorts_785_);
v___x_826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_826_, 0, v___x_825_);
lean_ctor_set(v___x_826_, 1, v_introductionTemplates_786_);
v___x_827_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_827_, 0, v___x_826_);
if (v_isShared_821_ == 0)
{
lean_ctor_set(v___x_820_, 0, v___x_827_);
v___x_829_ = v___x_820_;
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
v___x_834_ = l_Lean_Meta_mkLambdaFVars(v_xs_788_, v___y_832_, v___x_816_, v___x_803_, v___x_816_, v___x_803_, v___x_833_, v___y_797_, v___y_798_, v___y_799_, v___y_800_);
lean_dec_ref(v_xs_788_);
if (lean_ptr_tag(v___x_834_) == 0)
{
lean_object* v_toCold_835_; lean_object* v_options_836_; uint8_t v_hasTrace_837_; 
v_toCold_835_ = lean_ctor_get(v___y_799_, 0);
v_options_836_ = lean_ctor_get(v_toCold_835_, 2);
v_hasTrace_837_ = lean_ctor_get_uint8(v_options_836_, sizeof(void*)*1);
if (v_hasTrace_837_ == 0)
{
lean_object* v_a_838_; 
v_a_838_ = lean_ctor_get(v___x_834_, 0);
lean_inc(v_a_838_);
lean_dec_ref_known(v___x_834_, 1);
v___y_823_ = v_a_838_;
goto v___jp_822_;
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
v___y_823_ = v_a_839_;
goto v___jp_822_;
}
else
{
lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; 
v___x_844_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__13, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__13_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__13);
lean_inc(v_a_818_);
v___x_845_ = l_Lean_MessageData_ofExpr(v_a_818_);
v___x_846_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_846_, 0, v___x_844_);
lean_ctor_set(v___x_846_, 1, v___x_845_);
v___x_847_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(v___x_841_, v___x_846_, v___y_797_, v___y_798_, v___y_799_, v___y_800_);
if (lean_ptr_tag(v___x_847_) == 0)
{
lean_dec_ref_known(v___x_847_, 1);
v___y_823_ = v_a_839_;
goto v___jp_822_;
}
else
{
lean_object* v_a_848_; lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_855_; 
lean_dec(v_a_839_);
lean_del_object(v___x_820_);
lean_dec(v_a_818_);
lean_dec_ref(v_introductionTemplates_786_);
lean_dec_ref(v_boundSorts_785_);
lean_dec(v_source_784_);
lean_dec(v_name_783_);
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
lean_del_object(v___x_820_);
lean_dec(v_a_818_);
lean_dec_ref(v_introductionTemplates_786_);
lean_dec_ref(v_boundSorts_785_);
lean_dec(v_source_784_);
lean_dec(v_name_783_);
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
lean_dec(v_proof_x3f_815_);
lean_dec_ref(v_type_x27_814_);
lean_dec_ref(v_type_813_);
lean_dec_ref(v_xs_788_);
lean_dec_ref(v_value_787_);
lean_dec_ref(v_introductionTemplates_786_);
lean_dec_ref(v_boundSorts_785_);
lean_dec(v_source_784_);
lean_dec(v_name_783_);
v_a_869_ = lean_ctor_get(v___x_817_, 0);
v_isSharedCheck_876_ = !lean_is_exclusive(v___x_817_);
if (v_isSharedCheck_876_ == 0)
{
v___x_871_ = v___x_817_;
v_isShared_872_ = v_isSharedCheck_876_;
goto v_resetjp_870_;
}
else
{
lean_inc(v_a_869_);
lean_dec(v___x_817_);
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
lean_dec(v_proof_x3f_815_);
lean_dec_ref(v_type_x27_814_);
lean_dec_ref(v_type_813_);
lean_dec_ref(v_xs_788_);
lean_dec_ref(v_value_787_);
lean_dec_ref(v_introductionTemplates_786_);
lean_dec_ref(v_boundSorts_785_);
lean_dec(v_source_784_);
lean_dec(v_name_783_);
v___x_877_ = lean_box(0);
if (v_isShared_812_ == 0)
{
lean_ctor_set(v___x_811_, 0, v___x_877_);
v___x_879_ = v___x_811_;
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
lean_dec_ref(v_xs_788_);
lean_dec_ref(v_value_787_);
lean_dec_ref(v_introductionTemplates_786_);
lean_dec_ref(v_boundSorts_785_);
lean_dec(v_source_784_);
lean_dec(v_name_783_);
v_a_882_ = lean_ctor_get(v___x_808_, 0);
v_isSharedCheck_889_ = !lean_is_exclusive(v___x_808_);
if (v_isSharedCheck_889_ == 0)
{
v___x_884_ = v___x_808_;
v_isShared_885_ = v_isSharedCheck_889_;
goto v_resetjp_883_;
}
else
{
lean_inc(v_a_882_);
lean_dec(v___x_808_);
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
lean_dec_ref(v_xs_788_);
lean_dec_ref(v_value_787_);
lean_dec_ref(v_introductionTemplates_786_);
lean_dec_ref(v_boundSorts_785_);
lean_dec(v_source_784_);
lean_dec(v_name_783_);
lean_dec_ref(v_rewrite_782_);
v_a_890_ = lean_ctor_get(v___x_806_, 0);
v_isSharedCheck_897_ = !lean_is_exclusive(v___x_806_);
if (v_isSharedCheck_897_ == 0)
{
v___x_892_ = v___x_806_;
v_isShared_893_ = v_isSharedCheck_897_;
goto v_resetjp_891_;
}
else
{
lean_inc(v_a_890_);
lean_dec(v___x_806_);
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
lean_object* v_introductionTemplates_903_ = _args[5];
lean_object* v_value_904_ = _args[6];
lean_object* v_xs_905_ = _args[7];
lean_object* v_body_906_ = _args[8];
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
lean_object* v___y_918_ = _args[20];
_start:
{
lean_object* v_res_919_; 
v_res_919_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0(v___x_898_, v_rewrite_899_, v_name_900_, v_source_901_, v_boundSorts_902_, v_introductionTemplates_903_, v_value_904_, v_xs_905_, v_body_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_, v___y_915_, v___y_916_, v___y_917_);
lean_dec(v___y_917_);
lean_dec_ref(v___y_916_);
lean_dec(v___y_915_);
lean_dec_ref(v___y_914_);
lean_dec(v___y_913_);
lean_dec_ref(v___y_912_);
lean_dec(v___y_911_);
lean_dec_ref(v___y_910_);
lean_dec(v___y_909_);
lean_dec(v___y_908_);
lean_dec_ref(v___y_907_);
lean_dec(v___x_898_);
return v_res_919_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact(lean_object* v_rewrite_920_, lean_object* v_fact_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_, lean_object* v_a_925_, lean_object* v_a_926_, lean_object* v_a_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_){
_start:
{
lean_object* v_toQuantifiedFact_934_; lean_object* v_hyp_935_; lean_object* v_introductionTemplates_936_; lean_object* v_boundSorts_937_; lean_object* v_name_938_; lean_object* v_type_939_; lean_object* v_value_940_; lean_object* v_source_941_; lean_object* v_n_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___f_945_; lean_object* v___x_946_; uint8_t v___x_947_; lean_object* v___x_948_; 
v_toQuantifiedFact_934_ = lean_ctor_get(v_fact_921_, 0);
lean_inc_ref(v_toQuantifiedFact_934_);
v_hyp_935_ = lean_ctor_get(v_toQuantifiedFact_934_, 0);
lean_inc_ref(v_hyp_935_);
v_introductionTemplates_936_ = lean_ctor_get(v_fact_921_, 1);
lean_inc_ref(v_introductionTemplates_936_);
lean_dec_ref(v_fact_921_);
v_boundSorts_937_ = lean_ctor_get(v_toQuantifiedFact_934_, 1);
lean_inc_ref(v_boundSorts_937_);
lean_dec_ref(v_toQuantifiedFact_934_);
v_name_938_ = lean_ctor_get(v_hyp_935_, 0);
lean_inc(v_name_938_);
v_type_939_ = lean_ctor_get(v_hyp_935_, 1);
lean_inc_ref(v_type_939_);
v_value_940_ = lean_ctor_get(v_hyp_935_, 2);
lean_inc_ref(v_value_940_);
v_source_941_ = lean_ctor_get(v_hyp_935_, 3);
lean_inc(v_source_941_);
lean_dec_ref(v_hyp_935_);
v_n_942_ = lean_array_get_size(v_boundSorts_937_);
v___x_943_ = lean_unsigned_to_nat(2u);
v___x_944_ = lean_nat_mul(v___x_943_, v_n_942_);
lean_inc(v___x_944_);
v___f_945_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___boxed), 21, 7);
lean_closure_set(v___f_945_, 0, v___x_944_);
lean_closure_set(v___f_945_, 1, v_rewrite_920_);
lean_closure_set(v___f_945_, 2, v_name_938_);
lean_closure_set(v___f_945_, 3, v_source_941_);
lean_closure_set(v___f_945_, 4, v_boundSorts_937_);
lean_closure_set(v___f_945_, 5, v_introductionTemplates_936_);
lean_closure_set(v___f_945_, 6, v_value_940_);
v___x_946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_946_, 0, v___x_944_);
v___x_947_ = 0;
v___x_948_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__2___redArg(v_type_939_, v___x_946_, v___f_945_, v___x_947_, v___x_947_, v_a_922_, v_a_923_, v_a_924_, v_a_925_, v_a_926_, v_a_927_, v_a_928_, v_a_929_, v_a_930_, v_a_931_, v_a_932_);
return v___x_948_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___boxed(lean_object* v_rewrite_949_, lean_object* v_fact_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_){
_start:
{
lean_object* v_res_963_; 
v_res_963_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact(v_rewrite_949_, v_fact_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_, v_a_958_, v_a_959_, v_a_960_, v_a_961_);
lean_dec(v_a_961_);
lean_dec_ref(v_a_960_);
lean_dec(v_a_959_);
lean_dec_ref(v_a_958_);
lean_dec(v_a_957_);
lean_dec_ref(v_a_956_);
lean_dec(v_a_955_);
lean_dec_ref(v_a_954_);
lean_dec(v_a_953_);
lean_dec(v_a_952_);
lean_dec_ref(v_a_951_);
return v_res_963_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1(lean_object* v_cls_964_, lean_object* v_msg_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_){
_start:
{
lean_object* v___x_978_; 
v___x_978_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(v_cls_964_, v_msg_965_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
return v___x_978_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___boxed(lean_object* v_cls_979_, lean_object* v_msg_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_){
_start:
{
lean_object* v_res_993_; 
v_res_993_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1(v_cls_979_, v_msg_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_);
lean_dec(v___y_991_);
lean_dec_ref(v___y_990_);
lean_dec(v___y_989_);
lean_dec_ref(v___y_988_);
lean_dec(v___y_987_);
lean_dec_ref(v___y_986_);
lean_dec(v___y_985_);
lean_dec_ref(v___y_984_);
lean_dec(v___y_983_);
lean_dec(v___y_982_);
lean_dec_ref(v___y_981_);
return v_res_993_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; 
v___x_994_ = lean_unsigned_to_nat(32u);
v___x_995_ = lean_mk_empty_array_with_capacity(v___x_994_);
v___x_996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_996_, 0, v___x_995_);
return v___x_996_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; 
v___x_997_ = ((size_t)5ULL);
v___x_998_ = lean_unsigned_to_nat(0u);
v___x_999_ = lean_unsigned_to_nat(32u);
v___x_1000_ = lean_mk_empty_array_with_capacity(v___x_999_);
v___x_1001_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__0);
v___x_1002_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1002_, 0, v___x_1001_);
lean_ctor_set(v___x_1002_, 1, v___x_1000_);
lean_ctor_set(v___x_1002_, 2, v___x_998_);
lean_ctor_set(v___x_1002_, 3, v___x_998_);
lean_ctor_set_usize(v___x_1002_, 4, v___x_997_);
return v___x_1002_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(lean_object* v___y_1003_){
_start:
{
lean_object* v___x_1005_; lean_object* v_traceState_1006_; lean_object* v_traces_1007_; lean_object* v___x_1008_; lean_object* v_traceState_1009_; lean_object* v_env_1010_; lean_object* v_nextMacroScope_1011_; lean_object* v_ngen_1012_; lean_object* v_auxDeclNGen_1013_; lean_object* v_cache_1014_; lean_object* v_recordedDeps_1015_; lean_object* v_messages_1016_; lean_object* v_infoState_1017_; lean_object* v_snapshotTasks_1018_; lean_object* v___x_1020_; uint8_t v_isShared_1021_; uint8_t v_isSharedCheck_1037_; 
v___x_1005_ = lean_st_ref_get(v___y_1003_);
v_traceState_1006_ = lean_ctor_get(v___x_1005_, 4);
lean_inc_ref(v_traceState_1006_);
lean_dec(v___x_1005_);
v_traces_1007_ = lean_ctor_get(v_traceState_1006_, 0);
lean_inc_ref(v_traces_1007_);
lean_dec_ref(v_traceState_1006_);
v___x_1008_ = lean_st_ref_take(v___y_1003_);
v_traceState_1009_ = lean_ctor_get(v___x_1008_, 4);
v_env_1010_ = lean_ctor_get(v___x_1008_, 0);
v_nextMacroScope_1011_ = lean_ctor_get(v___x_1008_, 1);
v_ngen_1012_ = lean_ctor_get(v___x_1008_, 2);
v_auxDeclNGen_1013_ = lean_ctor_get(v___x_1008_, 3);
v_cache_1014_ = lean_ctor_get(v___x_1008_, 5);
v_recordedDeps_1015_ = lean_ctor_get(v___x_1008_, 6);
v_messages_1016_ = lean_ctor_get(v___x_1008_, 7);
v_infoState_1017_ = lean_ctor_get(v___x_1008_, 8);
v_snapshotTasks_1018_ = lean_ctor_get(v___x_1008_, 9);
v_isSharedCheck_1037_ = !lean_is_exclusive(v___x_1008_);
if (v_isSharedCheck_1037_ == 0)
{
v___x_1020_ = v___x_1008_;
v_isShared_1021_ = v_isSharedCheck_1037_;
goto v_resetjp_1019_;
}
else
{
lean_inc(v_snapshotTasks_1018_);
lean_inc(v_infoState_1017_);
lean_inc(v_messages_1016_);
lean_inc(v_recordedDeps_1015_);
lean_inc(v_cache_1014_);
lean_inc(v_traceState_1009_);
lean_inc(v_auxDeclNGen_1013_);
lean_inc(v_ngen_1012_);
lean_inc(v_nextMacroScope_1011_);
lean_inc(v_env_1010_);
lean_dec(v___x_1008_);
v___x_1020_ = lean_box(0);
v_isShared_1021_ = v_isSharedCheck_1037_;
goto v_resetjp_1019_;
}
v_resetjp_1019_:
{
uint64_t v_tid_1022_; lean_object* v___x_1024_; uint8_t v_isShared_1025_; uint8_t v_isSharedCheck_1035_; 
v_tid_1022_ = lean_ctor_get_uint64(v_traceState_1009_, sizeof(void*)*1);
v_isSharedCheck_1035_ = !lean_is_exclusive(v_traceState_1009_);
if (v_isSharedCheck_1035_ == 0)
{
lean_object* v_unused_1036_; 
v_unused_1036_ = lean_ctor_get(v_traceState_1009_, 0);
lean_dec(v_unused_1036_);
v___x_1024_ = v_traceState_1009_;
v_isShared_1025_ = v_isSharedCheck_1035_;
goto v_resetjp_1023_;
}
else
{
lean_dec(v_traceState_1009_);
v___x_1024_ = lean_box(0);
v_isShared_1025_ = v_isSharedCheck_1035_;
goto v_resetjp_1023_;
}
v_resetjp_1023_:
{
lean_object* v___x_1026_; lean_object* v___x_1028_; 
v___x_1026_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___closed__1);
if (v_isShared_1025_ == 0)
{
lean_ctor_set(v___x_1024_, 0, v___x_1026_);
v___x_1028_ = v___x_1024_;
goto v_reusejp_1027_;
}
else
{
lean_object* v_reuseFailAlloc_1034_; 
v_reuseFailAlloc_1034_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1034_, 0, v___x_1026_);
lean_ctor_set_uint64(v_reuseFailAlloc_1034_, sizeof(void*)*1, v_tid_1022_);
v___x_1028_ = v_reuseFailAlloc_1034_;
goto v_reusejp_1027_;
}
v_reusejp_1027_:
{
lean_object* v___x_1030_; 
if (v_isShared_1021_ == 0)
{
lean_ctor_set(v___x_1020_, 4, v___x_1028_);
v___x_1030_ = v___x_1020_;
goto v_reusejp_1029_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v_env_1010_);
lean_ctor_set(v_reuseFailAlloc_1033_, 1, v_nextMacroScope_1011_);
lean_ctor_set(v_reuseFailAlloc_1033_, 2, v_ngen_1012_);
lean_ctor_set(v_reuseFailAlloc_1033_, 3, v_auxDeclNGen_1013_);
lean_ctor_set(v_reuseFailAlloc_1033_, 4, v___x_1028_);
lean_ctor_set(v_reuseFailAlloc_1033_, 5, v_cache_1014_);
lean_ctor_set(v_reuseFailAlloc_1033_, 6, v_recordedDeps_1015_);
lean_ctor_set(v_reuseFailAlloc_1033_, 7, v_messages_1016_);
lean_ctor_set(v_reuseFailAlloc_1033_, 8, v_infoState_1017_);
lean_ctor_set(v_reuseFailAlloc_1033_, 9, v_snapshotTasks_1018_);
v___x_1030_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1029_;
}
v_reusejp_1029_:
{
lean_object* v___x_1031_; lean_object* v___x_1032_; 
v___x_1031_ = lean_st_ref_put(v___y_1003_, v___x_1030_);
v___x_1032_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1032_, 0, v_traces_1007_);
return v___x_1032_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg___boxed(lean_object* v___y_1038_, lean_object* v___y_1039_){
_start:
{
lean_object* v_res_1040_; 
v_res_1040_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_1038_);
lean_dec(v___y_1038_);
return v_res_1040_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1(lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_){
_start:
{
lean_object* v___x_1053_; 
v___x_1053_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_1051_);
return v___x_1053_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___boxed(lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_){
_start:
{
lean_object* v_res_1066_; 
v_res_1066_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1(v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_);
lean_dec(v___y_1064_);
lean_dec_ref(v___y_1063_);
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
lean_dec(v___y_1060_);
lean_dec_ref(v___y_1059_);
lean_dec(v___y_1058_);
lean_dec_ref(v___y_1057_);
lean_dec(v___y_1056_);
lean_dec(v___y_1055_);
lean_dec_ref(v___y_1054_);
return v_res_1066_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(lean_object* v_opts_1067_, lean_object* v_opt_1068_){
_start:
{
lean_object* v_name_1069_; lean_object* v_defValue_1070_; lean_object* v_map_1071_; lean_object* v___x_1072_; 
v_name_1069_ = lean_ctor_get(v_opt_1068_, 0);
v_defValue_1070_ = lean_ctor_get(v_opt_1068_, 1);
v_map_1071_ = lean_ctor_get(v_opts_1067_, 0);
v___x_1072_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1071_, v_name_1069_);
if (!lean_is_scalar(v___x_1072_))
{
lean_object* v_val_1074_; 
v_val_1074_ = lean_ctor_get(v___x_1072_, 0);
lean_inc(v_val_1074_);
lean_dec_ref_known(v___x_1072_, 1);
if (lean_obj_tag(v_val_1074_) == 1)
{
uint8_t v_v_1075_; 
v_v_1075_ = lean_ctor_get_uint8(v_val_1074_, 0);
lean_dec_ref_known(v_val_1074_, 0);
return v_v_1075_;
}
else
{
uint8_t v___x_1076_; 
lean_dec(v_val_1074_);
v___x_1076_ = lean_unbox(v_defValue_1070_);
return v___x_1076_;
}
}
else
{
uint8_t v___x_1073_; 
v___x_1073_ = lean_unbox(v_defValue_1070_);
return v___x_1073_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2___boxed(lean_object* v_opts_1077_, lean_object* v_opt_1078_){
_start:
{
uint8_t v_res_1079_; lean_object* v_r_1080_; 
v_res_1079_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1077_, v_opt_1078_);
lean_dec_ref(v_opt_1078_);
lean_dec_ref(v_opts_1077_);
v_r_1080_ = lean_box(v_res_1079_);
return v_r_1080_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; 
v___x_1082_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__0));
v___x_1083_ = l_Lean_stringToMessageData(v___x_1082_);
return v___x_1083_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0(lean_object* v_x_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_){
_start:
{
lean_object* v___x_1097_; lean_object* v___x_1098_; 
v___x_1097_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___closed__1);
v___x_1098_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1097_);
return v___x_1098_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0___boxed(lean_object* v_x_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_){
_start:
{
lean_object* v_res_1112_; 
v_res_1112_ = l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__0(v_x_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_);
lean_dec(v___y_1110_);
lean_dec_ref(v___y_1109_);
lean_dec(v___y_1108_);
lean_dec_ref(v___y_1107_);
lean_dec(v___y_1106_);
lean_dec_ref(v___y_1105_);
lean_dec(v___y_1104_);
lean_dec_ref(v___y_1103_);
lean_dec(v___y_1102_);
lean_dec(v___y_1101_);
lean_dec_ref(v___y_1100_);
lean_dec_ref(v_x_1099_);
return v_res_1112_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0(lean_object* v_dsimpMethods_1113_, lean_object* v_dsimpConfig_1114_, lean_object* v_simpMethods_1115_, lean_object* v_simpConfig_1116_, lean_object* v_type_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_){
_start:
{
uint8_t v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; 
v___x_1130_ = 0;
v___x_1131_ = lean_box(0);
v___x_1132_ = lean_box(6);
lean_inc_ref(v_type_1117_);
v___x_1133_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1133_, 0, v___x_1131_);
lean_ctor_set(v___x_1133_, 1, v_type_1117_);
lean_ctor_set(v___x_1133_, 2, v_type_1117_);
lean_ctor_set(v___x_1133_, 3, v___x_1132_);
v___x_1134_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(v___x_1130_, v_dsimpMethods_1113_, v_dsimpConfig_1114_, v___x_1133_, v___y_1119_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_);
if (lean_ptr_tag(v___x_1134_) == 0)
{
lean_object* v_a_1135_; lean_object* v_type_1136_; uint8_t v___x_1137_; lean_object* v___x_1138_; 
v_a_1135_ = lean_ctor_get(v___x_1134_, 0);
lean_inc(v_a_1135_);
lean_dec_ref_known(v___x_1134_, 1);
v_type_1136_ = lean_ctor_get(v_a_1135_, 1);
lean_inc_ref_n(v_type_1136_, 2);
lean_dec(v_a_1135_);
v___x_1137_ = 0;
v___x_1138_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpExpr___redArg(v___x_1137_, v_simpMethods_1115_, v_simpConfig_1116_, v_type_1136_, v___y_1119_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_);
if (lean_ptr_tag(v___x_1138_) == 0)
{
lean_object* v_a_1139_; lean_object* v___x_1141_; uint8_t v_isShared_1142_; uint8_t v_isSharedCheck_1155_; 
v_a_1139_ = lean_ctor_get(v___x_1138_, 0);
v_isSharedCheck_1155_ = !lean_is_exclusive(v___x_1138_);
if (v_isSharedCheck_1155_ == 0)
{
v___x_1141_ = v___x_1138_;
v_isShared_1142_ = v_isSharedCheck_1155_;
goto v_resetjp_1140_;
}
else
{
lean_inc(v_a_1139_);
lean_dec(v___x_1138_);
v___x_1141_ = lean_box(0);
v_isShared_1142_ = v_isSharedCheck_1155_;
goto v_resetjp_1140_;
}
v_resetjp_1140_:
{
if (lean_obj_tag(v_a_1139_) == 0)
{
lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1146_; 
lean_dec_ref_known(v_a_1139_, 0);
v___x_1143_ = lean_box(0);
lean_inc_ref(v_type_1136_);
v___x_1144_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1144_, 0, v_type_1136_);
lean_ctor_set(v___x_1144_, 1, v_type_1136_);
lean_ctor_set(v___x_1144_, 2, v___x_1143_);
if (v_isShared_1142_ == 0)
{
lean_ctor_set(v___x_1141_, 0, v___x_1144_);
v___x_1146_ = v___x_1141_;
goto v_reusejp_1145_;
}
else
{
lean_object* v_reuseFailAlloc_1147_; 
v_reuseFailAlloc_1147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1147_, 0, v___x_1144_);
v___x_1146_ = v_reuseFailAlloc_1147_;
goto v_reusejp_1145_;
}
v_reusejp_1145_:
{
return v___x_1146_;
}
}
else
{
lean_object* v_e_x27_1148_; lean_object* v_proof_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1153_; 
v_e_x27_1148_ = lean_ctor_get(v_a_1139_, 0);
lean_inc_ref(v_e_x27_1148_);
v_proof_1149_ = lean_ctor_get(v_a_1139_, 1);
lean_inc_ref(v_proof_1149_);
lean_dec_ref_known(v_a_1139_, 2);
v___x_1150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1150_, 0, v_proof_1149_);
v___x_1151_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1151_, 0, v_type_1136_);
lean_ctor_set(v___x_1151_, 1, v_e_x27_1148_);
lean_ctor_set(v___x_1151_, 2, v___x_1150_);
if (v_isShared_1142_ == 0)
{
lean_ctor_set(v___x_1141_, 0, v___x_1151_);
v___x_1153_ = v___x_1141_;
goto v_reusejp_1152_;
}
else
{
lean_object* v_reuseFailAlloc_1154_; 
v_reuseFailAlloc_1154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1154_, 0, v___x_1151_);
v___x_1153_ = v_reuseFailAlloc_1154_;
goto v_reusejp_1152_;
}
v_reusejp_1152_:
{
return v___x_1153_;
}
}
}
}
else
{
lean_object* v_a_1156_; lean_object* v___x_1158_; uint8_t v_isShared_1159_; uint8_t v_isSharedCheck_1163_; 
lean_dec_ref(v_type_1136_);
v_a_1156_ = lean_ctor_get(v___x_1138_, 0);
v_isSharedCheck_1163_ = !lean_is_exclusive(v___x_1138_);
if (v_isSharedCheck_1163_ == 0)
{
v___x_1158_ = v___x_1138_;
v_isShared_1159_ = v_isSharedCheck_1163_;
goto v_resetjp_1157_;
}
else
{
lean_inc(v_a_1156_);
lean_dec(v___x_1138_);
v___x_1158_ = lean_box(0);
v_isShared_1159_ = v_isSharedCheck_1163_;
goto v_resetjp_1157_;
}
v_resetjp_1157_:
{
lean_object* v___x_1161_; 
if (v_isShared_1159_ == 0)
{
v___x_1161_ = v___x_1158_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1162_; 
v_reuseFailAlloc_1162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1162_, 0, v_a_1156_);
v___x_1161_ = v_reuseFailAlloc_1162_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
return v___x_1161_;
}
}
}
}
else
{
lean_object* v_a_1164_; lean_object* v___x_1166_; uint8_t v_isShared_1167_; uint8_t v_isSharedCheck_1171_; 
lean_dec_ref(v_simpConfig_1116_);
lean_dec_ref(v_simpMethods_1115_);
v_a_1164_ = lean_ctor_get(v___x_1134_, 0);
v_isSharedCheck_1171_ = !lean_is_exclusive(v___x_1134_);
if (v_isSharedCheck_1171_ == 0)
{
v___x_1166_ = v___x_1134_;
v_isShared_1167_ = v_isSharedCheck_1171_;
goto v_resetjp_1165_;
}
else
{
lean_inc(v_a_1164_);
lean_dec(v___x_1134_);
v___x_1166_ = lean_box(0);
v_isShared_1167_ = v_isSharedCheck_1171_;
goto v_resetjp_1165_;
}
v_resetjp_1165_:
{
lean_object* v___x_1169_; 
if (v_isShared_1167_ == 0)
{
v___x_1169_ = v___x_1166_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v_a_1164_);
v___x_1169_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
return v___x_1169_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0___boxed(lean_object** _args){
lean_object* v_dsimpMethods_1172_ = _args[0];
lean_object* v_dsimpConfig_1173_ = _args[1];
lean_object* v_simpMethods_1174_ = _args[2];
lean_object* v_simpConfig_1175_ = _args[3];
lean_object* v_type_1176_ = _args[4];
lean_object* v___y_1177_ = _args[5];
lean_object* v___y_1178_ = _args[6];
lean_object* v___y_1179_ = _args[7];
lean_object* v___y_1180_ = _args[8];
lean_object* v___y_1181_ = _args[9];
lean_object* v___y_1182_ = _args[10];
lean_object* v___y_1183_ = _args[11];
lean_object* v___y_1184_ = _args[12];
lean_object* v___y_1185_ = _args[13];
lean_object* v___y_1186_ = _args[14];
lean_object* v___y_1187_ = _args[15];
lean_object* v___y_1188_ = _args[16];
_start:
{
lean_object* v_res_1189_; 
v_res_1189_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0(v_dsimpMethods_1172_, v_dsimpConfig_1173_, v_simpMethods_1174_, v_simpConfig_1175_, v_type_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_);
lean_dec(v___y_1187_);
lean_dec_ref(v___y_1186_);
lean_dec(v___y_1185_);
lean_dec_ref(v___y_1184_);
lean_dec(v___y_1183_);
lean_dec_ref(v___y_1182_);
lean_dec(v___y_1181_);
lean_dec_ref(v___y_1180_);
lean_dec(v___y_1179_);
lean_dec(v___y_1178_);
lean_dec_ref(v___y_1177_);
return v_res_1189_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(lean_object* v_dsimpMethods_1190_, lean_object* v_dsimpConfig_1191_, lean_object* v_simpMethods_1192_, lean_object* v_simpConfig_1193_, lean_object* v_as_1194_, size_t v_i_1195_, size_t v_stop_1196_, lean_object* v_b_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_){
_start:
{
lean_object* v_a_1211_; uint8_t v___x_1215_; 
v___x_1215_ = lean_usize_dec_eq(v_i_1195_, v_stop_1196_);
if (v___x_1215_ == 0)
{
lean_object* v___f_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; 
lean_inc_ref(v_simpConfig_1193_);
lean_inc_ref(v_simpMethods_1192_);
lean_inc_ref(v_dsimpConfig_1191_);
lean_inc_ref(v_dsimpMethods_1190_);
v___f_1216_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___lam__0___boxed), 17, 4);
lean_closure_set(v___f_1216_, 0, v_dsimpMethods_1190_);
lean_closure_set(v___f_1216_, 1, v_dsimpConfig_1191_);
lean_closure_set(v___f_1216_, 2, v_simpMethods_1192_);
lean_closure_set(v___f_1216_, 3, v_simpConfig_1193_);
v___x_1217_ = lean_array_uget_borrowed(v_as_1194_, v_i_1195_);
lean_inc(v___x_1217_);
v___x_1218_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact(v___f_1216_, v___x_1217_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_);
if (lean_ptr_tag(v___x_1218_) == 0)
{
lean_object* v_a_1219_; 
v_a_1219_ = lean_ctor_get(v___x_1218_, 0);
lean_inc(v_a_1219_);
lean_dec_ref_known(v___x_1218_, 1);
if (!lean_is_scalar(v_a_1219_))
{
lean_object* v_val_1220_; lean_object* v___x_1221_; 
v_val_1220_ = lean_ctor_get(v_a_1219_, 0);
lean_inc(v_val_1220_);
lean_dec_ref_known(v_a_1219_, 1);
v___x_1221_ = lean_array_push(v_b_1197_, v_val_1220_);
v_a_1211_ = v___x_1221_;
goto v___jp_1210_;
}
else
{
v_a_1211_ = v_b_1197_;
goto v___jp_1210_;
}
}
else
{
lean_object* v_a_1222_; lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1229_; 
lean_dec_ref(v_b_1197_);
lean_dec_ref(v_simpConfig_1193_);
lean_dec_ref(v_simpMethods_1192_);
lean_dec_ref(v_dsimpConfig_1191_);
lean_dec_ref(v_dsimpMethods_1190_);
v_a_1222_ = lean_ctor_get(v___x_1218_, 0);
v_isSharedCheck_1229_ = !lean_is_exclusive(v___x_1218_);
if (v_isSharedCheck_1229_ == 0)
{
v___x_1224_ = v___x_1218_;
v_isShared_1225_ = v_isSharedCheck_1229_;
goto v_resetjp_1223_;
}
else
{
lean_inc(v_a_1222_);
lean_dec(v___x_1218_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1229_;
goto v_resetjp_1223_;
}
v_resetjp_1223_:
{
lean_object* v___x_1227_; 
if (v_isShared_1225_ == 0)
{
v___x_1227_ = v___x_1224_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1228_; 
v_reuseFailAlloc_1228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1228_, 0, v_a_1222_);
v___x_1227_ = v_reuseFailAlloc_1228_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
return v___x_1227_;
}
}
}
}
else
{
lean_object* v___x_1230_; 
lean_dec_ref(v_simpConfig_1193_);
lean_dec_ref(v_simpMethods_1192_);
lean_dec_ref(v_dsimpConfig_1191_);
lean_dec_ref(v_dsimpMethods_1190_);
v___x_1230_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1230_, 0, v_b_1197_);
return v___x_1230_;
}
v___jp_1210_:
{
size_t v___x_1212_; size_t v___x_1213_; 
v___x_1212_ = ((size_t)1ULL);
v___x_1213_ = lean_usize_add(v_i_1195_, v___x_1212_);
v_i_1195_ = v___x_1213_;
v_b_1197_ = v_a_1211_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0___boxed(lean_object** _args){
lean_object* v_dsimpMethods_1231_ = _args[0];
lean_object* v_dsimpConfig_1232_ = _args[1];
lean_object* v_simpMethods_1233_ = _args[2];
lean_object* v_simpConfig_1234_ = _args[3];
lean_object* v_as_1235_ = _args[4];
lean_object* v_i_1236_ = _args[5];
lean_object* v_stop_1237_ = _args[6];
lean_object* v_b_1238_ = _args[7];
lean_object* v___y_1239_ = _args[8];
lean_object* v___y_1240_ = _args[9];
lean_object* v___y_1241_ = _args[10];
lean_object* v___y_1242_ = _args[11];
lean_object* v___y_1243_ = _args[12];
lean_object* v___y_1244_ = _args[13];
lean_object* v___y_1245_ = _args[14];
lean_object* v___y_1246_ = _args[15];
lean_object* v___y_1247_ = _args[16];
lean_object* v___y_1248_ = _args[17];
lean_object* v___y_1249_ = _args[18];
lean_object* v___y_1250_ = _args[19];
_start:
{
size_t v_i_boxed_1251_; size_t v_stop_boxed_1252_; lean_object* v_res_1253_; 
v_i_boxed_1251_ = lean_unbox_usize(v_i_1236_);
lean_dec(v_i_1236_);
v_stop_boxed_1252_ = lean_unbox_usize(v_stop_1237_);
lean_dec(v_stop_1237_);
v_res_1253_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(v_dsimpMethods_1231_, v_dsimpConfig_1232_, v_simpMethods_1233_, v_simpConfig_1234_, v_as_1235_, v_i_boxed_1251_, v_stop_boxed_1252_, v_b_1238_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_);
lean_dec(v___y_1249_);
lean_dec_ref(v___y_1248_);
lean_dec(v___y_1247_);
lean_dec_ref(v___y_1246_);
lean_dec(v___y_1245_);
lean_dec_ref(v___y_1244_);
lean_dec(v___y_1243_);
lean_dec_ref(v___y_1242_);
lean_dec(v___y_1241_);
lean_dec(v___y_1240_);
lean_dec_ref(v___y_1239_);
lean_dec_ref(v_as_1235_);
return v_res_1253_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0(lean_object* v_dsimpMethods_1256_, lean_object* v_dsimpConfig_1257_, lean_object* v_simpMethods_1258_, lean_object* v_simpConfig_1259_, lean_object* v_as_1260_, lean_object* v_start_1261_, lean_object* v_stop_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_){
_start:
{
lean_object* v___x_1275_; uint8_t v___x_1276_; 
v___x_1275_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0___closed__0));
v___x_1276_ = lean_nat_dec_lt(v_start_1261_, v_stop_1262_);
if (v___x_1276_ == 0)
{
lean_object* v___x_1277_; 
lean_dec_ref(v_simpConfig_1259_);
lean_dec_ref(v_simpMethods_1258_);
lean_dec_ref(v_dsimpConfig_1257_);
lean_dec_ref(v_dsimpMethods_1256_);
v___x_1277_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1277_, 0, v___x_1275_);
return v___x_1277_;
}
else
{
lean_object* v___x_1278_; uint8_t v___x_1279_; 
v___x_1278_ = lean_array_get_size(v_as_1260_);
v___x_1279_ = lean_nat_dec_le(v_stop_1262_, v___x_1278_);
if (v___x_1279_ == 0)
{
uint8_t v___x_1280_; 
v___x_1280_ = lean_nat_dec_lt(v_start_1261_, v___x_1278_);
if (v___x_1280_ == 0)
{
lean_object* v___x_1281_; 
lean_dec_ref(v_simpConfig_1259_);
lean_dec_ref(v_simpMethods_1258_);
lean_dec_ref(v_dsimpConfig_1257_);
lean_dec_ref(v_dsimpMethods_1256_);
v___x_1281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1281_, 0, v___x_1275_);
return v___x_1281_;
}
else
{
size_t v___x_1282_; size_t v___x_1283_; lean_object* v___x_1284_; 
v___x_1282_ = lean_usize_of_nat(v_start_1261_);
v___x_1283_ = lean_usize_of_nat(v___x_1278_);
v___x_1284_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(v_dsimpMethods_1256_, v_dsimpConfig_1257_, v_simpMethods_1258_, v_simpConfig_1259_, v_as_1260_, v___x_1282_, v___x_1283_, v___x_1275_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_);
return v___x_1284_;
}
}
else
{
size_t v___x_1285_; size_t v___x_1286_; lean_object* v___x_1287_; 
v___x_1285_ = lean_usize_of_nat(v_start_1261_);
v___x_1286_ = lean_usize_of_nat(v_stop_1262_);
v___x_1287_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0_spec__0(v_dsimpMethods_1256_, v_dsimpConfig_1257_, v_simpMethods_1258_, v_simpConfig_1259_, v_as_1260_, v___x_1285_, v___x_1286_, v___x_1275_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_);
return v___x_1287_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0___boxed(lean_object** _args){
lean_object* v_dsimpMethods_1288_ = _args[0];
lean_object* v_dsimpConfig_1289_ = _args[1];
lean_object* v_simpMethods_1290_ = _args[2];
lean_object* v_simpConfig_1291_ = _args[3];
lean_object* v_as_1292_ = _args[4];
lean_object* v_start_1293_ = _args[5];
lean_object* v_stop_1294_ = _args[6];
lean_object* v___y_1295_ = _args[7];
lean_object* v___y_1296_ = _args[8];
lean_object* v___y_1297_ = _args[9];
lean_object* v___y_1298_ = _args[10];
lean_object* v___y_1299_ = _args[11];
lean_object* v___y_1300_ = _args[12];
lean_object* v___y_1301_ = _args[13];
lean_object* v___y_1302_ = _args[14];
lean_object* v___y_1303_ = _args[15];
lean_object* v___y_1304_ = _args[16];
lean_object* v___y_1305_ = _args[17];
lean_object* v___y_1306_ = _args[18];
_start:
{
lean_object* v_res_1307_; 
v_res_1307_ = l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0(v_dsimpMethods_1288_, v_dsimpConfig_1289_, v_simpMethods_1290_, v_simpConfig_1291_, v_as_1292_, v_start_1293_, v_stop_1294_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_);
lean_dec(v___y_1305_);
lean_dec_ref(v___y_1304_);
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
lean_dec(v___y_1301_);
lean_dec_ref(v___y_1300_);
lean_dec(v___y_1299_);
lean_dec_ref(v___y_1298_);
lean_dec(v___y_1297_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1295_);
lean_dec(v_stop_1294_);
lean_dec(v_start_1293_);
lean_dec_ref(v_as_1292_);
return v_res_1307_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1(lean_object* v_quantifiedFacts_1308_, lean_object* v_dsimpMethods_1309_, lean_object* v_dsimpConfig_1310_, lean_object* v_simpMethods_1311_, lean_object* v_simpConfig_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_){
_start:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; 
v___x_1325_ = lean_unsigned_to_nat(0u);
v___x_1326_ = lean_array_get_size(v_quantifiedFacts_1308_);
v___x_1327_ = l_Array_filterMapM___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__0(v_dsimpMethods_1309_, v_dsimpConfig_1310_, v_simpMethods_1311_, v_simpConfig_1312_, v_quantifiedFacts_1308_, v___x_1325_, v___x_1326_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_);
return v___x_1327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1___boxed(lean_object** _args){
lean_object* v_quantifiedFacts_1328_ = _args[0];
lean_object* v_dsimpMethods_1329_ = _args[1];
lean_object* v_dsimpConfig_1330_ = _args[2];
lean_object* v_simpMethods_1331_ = _args[3];
lean_object* v_simpConfig_1332_ = _args[4];
lean_object* v___y_1333_ = _args[5];
lean_object* v___y_1334_ = _args[6];
lean_object* v___y_1335_ = _args[7];
lean_object* v___y_1336_ = _args[8];
lean_object* v___y_1337_ = _args[9];
lean_object* v___y_1338_ = _args[10];
lean_object* v___y_1339_ = _args[11];
lean_object* v___y_1340_ = _args[12];
lean_object* v___y_1341_ = _args[13];
lean_object* v___y_1342_ = _args[14];
lean_object* v___y_1343_ = _args[15];
lean_object* v___y_1344_ = _args[16];
_start:
{
lean_object* v_res_1345_; 
v_res_1345_ = l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1(v_quantifiedFacts_1328_, v_dsimpMethods_1329_, v_dsimpConfig_1330_, v_simpMethods_1331_, v_simpConfig_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_);
lean_dec(v___y_1343_);
lean_dec_ref(v___y_1342_);
lean_dec(v___y_1341_);
lean_dec_ref(v___y_1340_);
lean_dec(v___y_1339_);
lean_dec_ref(v___y_1338_);
lean_dec(v___y_1337_);
lean_dec_ref(v___y_1336_);
lean_dec(v___y_1335_);
lean_dec(v___y_1334_);
lean_dec_ref(v___y_1333_);
lean_dec_ref(v_quantifiedFacts_1328_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(lean_object* v_x_1346_){
_start:
{
if (lean_ptr_tag(v_x_1346_) == 0)
{
lean_object* v_a_1348_; lean_object* v___x_1350_; uint8_t v_isShared_1351_; uint8_t v_isSharedCheck_1355_; 
v_a_1348_ = lean_ctor_get(v_x_1346_, 0);
v_isSharedCheck_1355_ = !lean_is_exclusive(v_x_1346_);
if (v_isSharedCheck_1355_ == 0)
{
v___x_1350_ = v_x_1346_;
v_isShared_1351_ = v_isSharedCheck_1355_;
goto v_resetjp_1349_;
}
else
{
lean_inc(v_a_1348_);
lean_dec(v_x_1346_);
v___x_1350_ = lean_box(0);
v_isShared_1351_ = v_isSharedCheck_1355_;
goto v_resetjp_1349_;
}
v_resetjp_1349_:
{
lean_object* v___x_1353_; 
if (v_isShared_1351_ == 0)
{
lean_ctor_set_tag(v___x_1350_, 1);
v___x_1353_ = v___x_1350_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v_a_1348_);
v___x_1353_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
return v___x_1353_;
}
}
}
else
{
lean_object* v_a_1356_; lean_object* v___x_1358_; uint8_t v_isShared_1359_; uint8_t v_isSharedCheck_1363_; 
v_a_1356_ = lean_ctor_get(v_x_1346_, 0);
v_isSharedCheck_1363_ = !lean_is_exclusive(v_x_1346_);
if (v_isSharedCheck_1363_ == 0)
{
v___x_1358_ = v_x_1346_;
v_isShared_1359_ = v_isSharedCheck_1363_;
goto v_resetjp_1357_;
}
else
{
lean_inc(v_a_1356_);
lean_dec(v_x_1346_);
v___x_1358_ = lean_box(0);
v_isShared_1359_ = v_isSharedCheck_1363_;
goto v_resetjp_1357_;
}
v_resetjp_1357_:
{
lean_object* v___x_1361_; 
if (v_isShared_1359_ == 0)
{
lean_ctor_set_tag(v___x_1358_, 0);
v___x_1361_ = v___x_1358_;
goto v_reusejp_1360_;
}
else
{
lean_object* v_reuseFailAlloc_1362_; 
v_reuseFailAlloc_1362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1362_, 0, v_a_1356_);
v___x_1361_ = v_reuseFailAlloc_1362_;
goto v_reusejp_1360_;
}
v_reusejp_1360_:
{
return v___x_1361_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg___boxed(lean_object* v_x_1364_, lean_object* v___y_1365_){
_start:
{
lean_object* v_res_1366_; 
v_res_1366_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_x_1364_);
return v_res_1366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(lean_object* v_opts_1367_, lean_object* v_opt_1368_){
_start:
{
lean_object* v_name_1369_; lean_object* v_defValue_1370_; lean_object* v_map_1371_; lean_object* v___x_1372_; 
v_name_1369_ = lean_ctor_get(v_opt_1368_, 0);
v_defValue_1370_ = lean_ctor_get(v_opt_1368_, 1);
v_map_1371_ = lean_ctor_get(v_opts_1367_, 0);
v___x_1372_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1371_, v_name_1369_);
if (!lean_is_scalar(v___x_1372_))
{
lean_object* v_val_1373_; 
v_val_1373_ = lean_ctor_get(v___x_1372_, 0);
lean_inc(v_val_1373_);
lean_dec_ref_known(v___x_1372_, 1);
if (lean_obj_tag(v_val_1373_) == 3)
{
lean_object* v_v_1374_; 
v_v_1374_ = lean_ctor_get(v_val_1373_, 0);
lean_inc(v_v_1374_);
lean_dec_ref_known(v_val_1373_, 1);
return v_v_1374_;
}
else
{
lean_dec(v_val_1373_);
lean_inc(v_defValue_1370_);
return v_defValue_1370_;
}
}
else
{
lean_inc(v_defValue_1370_);
return v_defValue_1370_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7___boxed(lean_object* v_opts_1375_, lean_object* v_opt_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1375_, v_opt_1376_);
lean_dec_ref(v_opt_1376_);
lean_dec_ref(v_opts_1375_);
return v_res_1377_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6(lean_object* v_e_1378_){
_start:
{
if (lean_ptr_tag(v_e_1378_) == 0)
{
uint8_t v___x_1379_; 
v___x_1379_ = 2;
return v___x_1379_;
}
else
{
uint8_t v___x_1380_; 
v___x_1380_ = 0;
return v___x_1380_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6___boxed(lean_object* v_e_1381_){
_start:
{
uint8_t v_res_1382_; lean_object* v_r_1383_; 
v_res_1382_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6(v_e_1381_);
lean_dec_ref(v_e_1381_);
v_r_1383_ = lean_box(v_res_1382_);
return v_r_1383_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5(size_t v_sz_1384_, size_t v_i_1385_, lean_object* v_bs_1386_){
_start:
{
uint8_t v___x_1387_; 
v___x_1387_ = lean_usize_dec_lt(v_i_1385_, v_sz_1384_);
if (v___x_1387_ == 0)
{
return v_bs_1386_;
}
else
{
lean_object* v_v_1388_; lean_object* v_msg_1389_; lean_object* v___x_1390_; lean_object* v_bs_x27_1391_; size_t v___x_1392_; size_t v___x_1393_; lean_object* v___x_1394_; 
v_v_1388_ = lean_array_uget_borrowed(v_bs_1386_, v_i_1385_);
v_msg_1389_ = lean_ctor_get(v_v_1388_, 1);
lean_inc_ref(v_msg_1389_);
v___x_1390_ = lean_unsigned_to_nat(0u);
v_bs_x27_1391_ = lean_array_uset(v_bs_1386_, v_i_1385_, v___x_1390_);
v___x_1392_ = ((size_t)1ULL);
v___x_1393_ = lean_usize_add(v_i_1385_, v___x_1392_);
v___x_1394_ = lean_array_uset(v_bs_x27_1391_, v_i_1385_, v_msg_1389_);
v_i_1385_ = v___x_1393_;
v_bs_1386_ = v___x_1394_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5___boxed(lean_object* v_sz_1396_, lean_object* v_i_1397_, lean_object* v_bs_1398_){
_start:
{
size_t v_sz_boxed_1399_; size_t v_i_boxed_1400_; lean_object* v_res_1401_; 
v_sz_boxed_1399_ = lean_unbox_usize(v_sz_1396_);
lean_dec(v_sz_1396_);
v_i_boxed_1400_ = lean_unbox_usize(v_i_1397_);
lean_dec(v_i_1397_);
v_res_1401_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5(v_sz_boxed_1399_, v_i_boxed_1400_, v_bs_1398_);
return v_res_1401_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(lean_object* v_oldTraces_1402_, lean_object* v_data_1403_, lean_object* v_ref_1404_, lean_object* v_msg_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_){
_start:
{
lean_object* v_toCold_1411_; lean_object* v_currRecDepth_1412_; lean_object* v_ref_1413_; uint16_t v_optionFlags_1414_; uint8_t v_suppressElabErrors_1415_; uint8_t v_checkDeprecated_1416_; uint8_t v_isRecordingDeps_1417_; lean_object* v_ref_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v_traceState_1421_; lean_object* v_traces_1422_; lean_object* v___x_1423_; size_t v_sz_1424_; size_t v___x_1425_; lean_object* v___x_1426_; lean_object* v_msg_1427_; lean_object* v___x_1428_; lean_object* v_a_1429_; lean_object* v___x_1431_; uint8_t v_isShared_1432_; uint8_t v_isSharedCheck_1467_; 
v_toCold_1411_ = lean_ctor_get(v___y_1408_, 0);
v_currRecDepth_1412_ = lean_ctor_get(v___y_1408_, 1);
v_ref_1413_ = lean_ctor_get(v___y_1408_, 2);
v_optionFlags_1414_ = lean_ctor_get_uint16(v___y_1408_, sizeof(void*)*3);
v_suppressElabErrors_1415_ = lean_ctor_get_uint8(v___y_1408_, sizeof(void*)*3 + 2);
v_checkDeprecated_1416_ = lean_ctor_get_uint8(v___y_1408_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1417_ = lean_ctor_get_uint8(v___y_1408_, sizeof(void*)*3 + 4);
v_ref_1418_ = l_Lean_replaceRef(v_ref_1404_, v_ref_1413_);
lean_inc(v_currRecDepth_1412_);
lean_inc_ref(v_toCold_1411_);
v___x_1419_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1419_, 0, v_toCold_1411_);
lean_ctor_set(v___x_1419_, 1, v_currRecDepth_1412_);
lean_ctor_set(v___x_1419_, 2, v_ref_1418_);
lean_ctor_set_uint16(v___x_1419_, sizeof(void*)*3, v_optionFlags_1414_);
lean_ctor_set_uint8(v___x_1419_, sizeof(void*)*3 + 2, v_suppressElabErrors_1415_);
lean_ctor_set_uint8(v___x_1419_, sizeof(void*)*3 + 3, v_checkDeprecated_1416_);
lean_ctor_set_uint8(v___x_1419_, sizeof(void*)*3 + 4, v_isRecordingDeps_1417_);
v___x_1420_ = lean_st_ref_get(v___y_1409_);
v_traceState_1421_ = lean_ctor_get(v___x_1420_, 4);
lean_inc_ref(v_traceState_1421_);
lean_dec(v___x_1420_);
v_traces_1422_ = lean_ctor_get(v_traceState_1421_, 0);
lean_inc_ref(v_traces_1422_);
lean_dec_ref(v_traceState_1421_);
v___x_1423_ = l_Lean_PersistentArray_toArray___redArg(v_traces_1422_);
lean_dec_ref(v_traces_1422_);
v_sz_1424_ = lean_array_size(v___x_1423_);
v___x_1425_ = ((size_t)0ULL);
v___x_1426_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4_spec__5(v_sz_1424_, v___x_1425_, v___x_1423_);
v_msg_1427_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_1427_, 0, v_data_1403_);
lean_ctor_set(v_msg_1427_, 1, v_msg_1405_);
lean_ctor_set(v_msg_1427_, 2, v___x_1426_);
v___x_1428_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1_spec__1(v_msg_1427_, v___y_1406_, v___y_1407_, v___x_1419_, v___y_1409_);
lean_dec_ref_known(v___x_1419_, 3);
v_a_1429_ = lean_ctor_get(v___x_1428_, 0);
v_isSharedCheck_1467_ = !lean_is_exclusive(v___x_1428_);
if (v_isSharedCheck_1467_ == 0)
{
v___x_1431_ = v___x_1428_;
v_isShared_1432_ = v_isSharedCheck_1467_;
goto v_resetjp_1430_;
}
else
{
lean_inc(v_a_1429_);
lean_dec(v___x_1428_);
v___x_1431_ = lean_box(0);
v_isShared_1432_ = v_isSharedCheck_1467_;
goto v_resetjp_1430_;
}
v_resetjp_1430_:
{
lean_object* v___x_1433_; lean_object* v_traceState_1434_; lean_object* v_env_1435_; lean_object* v_nextMacroScope_1436_; lean_object* v_ngen_1437_; lean_object* v_auxDeclNGen_1438_; lean_object* v_cache_1439_; lean_object* v_recordedDeps_1440_; lean_object* v_messages_1441_; lean_object* v_infoState_1442_; lean_object* v_snapshotTasks_1443_; lean_object* v___x_1445_; uint8_t v_isShared_1446_; uint8_t v_isSharedCheck_1466_; 
v___x_1433_ = lean_st_ref_take(v___y_1409_);
v_traceState_1434_ = lean_ctor_get(v___x_1433_, 4);
v_env_1435_ = lean_ctor_get(v___x_1433_, 0);
v_nextMacroScope_1436_ = lean_ctor_get(v___x_1433_, 1);
v_ngen_1437_ = lean_ctor_get(v___x_1433_, 2);
v_auxDeclNGen_1438_ = lean_ctor_get(v___x_1433_, 3);
v_cache_1439_ = lean_ctor_get(v___x_1433_, 5);
v_recordedDeps_1440_ = lean_ctor_get(v___x_1433_, 6);
v_messages_1441_ = lean_ctor_get(v___x_1433_, 7);
v_infoState_1442_ = lean_ctor_get(v___x_1433_, 8);
v_snapshotTasks_1443_ = lean_ctor_get(v___x_1433_, 9);
v_isSharedCheck_1466_ = !lean_is_exclusive(v___x_1433_);
if (v_isSharedCheck_1466_ == 0)
{
v___x_1445_ = v___x_1433_;
v_isShared_1446_ = v_isSharedCheck_1466_;
goto v_resetjp_1444_;
}
else
{
lean_inc(v_snapshotTasks_1443_);
lean_inc(v_infoState_1442_);
lean_inc(v_messages_1441_);
lean_inc(v_recordedDeps_1440_);
lean_inc(v_cache_1439_);
lean_inc(v_traceState_1434_);
lean_inc(v_auxDeclNGen_1438_);
lean_inc(v_ngen_1437_);
lean_inc(v_nextMacroScope_1436_);
lean_inc(v_env_1435_);
lean_dec(v___x_1433_);
v___x_1445_ = lean_box(0);
v_isShared_1446_ = v_isSharedCheck_1466_;
goto v_resetjp_1444_;
}
v_resetjp_1444_:
{
uint64_t v_tid_1447_; lean_object* v___x_1449_; uint8_t v_isShared_1450_; uint8_t v_isSharedCheck_1464_; 
v_tid_1447_ = lean_ctor_get_uint64(v_traceState_1434_, sizeof(void*)*1);
v_isSharedCheck_1464_ = !lean_is_exclusive(v_traceState_1434_);
if (v_isSharedCheck_1464_ == 0)
{
lean_object* v_unused_1465_; 
v_unused_1465_ = lean_ctor_get(v_traceState_1434_, 0);
lean_dec(v_unused_1465_);
v___x_1449_ = v_traceState_1434_;
v_isShared_1450_ = v_isSharedCheck_1464_;
goto v_resetjp_1448_;
}
else
{
lean_dec(v_traceState_1434_);
v___x_1449_ = lean_box(0);
v_isShared_1450_ = v_isSharedCheck_1464_;
goto v_resetjp_1448_;
}
v_resetjp_1448_:
{
lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1455_; 
v___x_1451_ = lean_box(0);
v___x_1452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1452_, 0, v_ref_1404_);
lean_ctor_set(v___x_1452_, 1, v_a_1429_);
v___x_1453_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_1402_, v___x_1452_);
if (v_isShared_1450_ == 0)
{
lean_ctor_set(v___x_1449_, 0, v___x_1453_);
v___x_1455_ = v___x_1449_;
goto v_reusejp_1454_;
}
else
{
lean_object* v_reuseFailAlloc_1463_; 
v_reuseFailAlloc_1463_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1463_, 0, v___x_1453_);
lean_ctor_set_uint64(v_reuseFailAlloc_1463_, sizeof(void*)*1, v_tid_1447_);
v___x_1455_ = v_reuseFailAlloc_1463_;
goto v_reusejp_1454_;
}
v_reusejp_1454_:
{
lean_object* v___x_1457_; 
if (v_isShared_1446_ == 0)
{
lean_ctor_set(v___x_1445_, 4, v___x_1455_);
v___x_1457_ = v___x_1445_;
goto v_reusejp_1456_;
}
else
{
lean_object* v_reuseFailAlloc_1462_; 
v_reuseFailAlloc_1462_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1462_, 0, v_env_1435_);
lean_ctor_set(v_reuseFailAlloc_1462_, 1, v_nextMacroScope_1436_);
lean_ctor_set(v_reuseFailAlloc_1462_, 2, v_ngen_1437_);
lean_ctor_set(v_reuseFailAlloc_1462_, 3, v_auxDeclNGen_1438_);
lean_ctor_set(v_reuseFailAlloc_1462_, 4, v___x_1455_);
lean_ctor_set(v_reuseFailAlloc_1462_, 5, v_cache_1439_);
lean_ctor_set(v_reuseFailAlloc_1462_, 6, v_recordedDeps_1440_);
lean_ctor_set(v_reuseFailAlloc_1462_, 7, v_messages_1441_);
lean_ctor_set(v_reuseFailAlloc_1462_, 8, v_infoState_1442_);
lean_ctor_set(v_reuseFailAlloc_1462_, 9, v_snapshotTasks_1443_);
v___x_1457_ = v_reuseFailAlloc_1462_;
goto v_reusejp_1456_;
}
v_reusejp_1456_:
{
lean_object* v___x_1458_; lean_object* v___x_1460_; 
v___x_1458_ = lean_st_ref_put(v___y_1409_, v___x_1457_);
if (v_isShared_1432_ == 0)
{
lean_ctor_set(v___x_1431_, 0, v___x_1451_);
v___x_1460_ = v___x_1431_;
goto v_reusejp_1459_;
}
else
{
lean_object* v_reuseFailAlloc_1461_; 
v_reuseFailAlloc_1461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1461_, 0, v___x_1451_);
v___x_1460_ = v_reuseFailAlloc_1461_;
goto v_reusejp_1459_;
}
v_reusejp_1459_:
{
return v___x_1460_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg___boxed(lean_object* v_oldTraces_1468_, lean_object* v_data_1469_, lean_object* v_ref_1470_, lean_object* v_msg_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_){
_start:
{
lean_object* v_res_1477_; 
v_res_1477_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(v_oldTraces_1468_, v_data_1469_, v_ref_1470_, v_msg_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
lean_dec(v___y_1475_);
lean_dec_ref(v___y_1474_);
lean_dec(v___y_1473_);
lean_dec_ref(v___y_1472_);
return v_res_1477_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1(void){
_start:
{
lean_object* v___x_1479_; lean_object* v___x_1480_; 
v___x_1479_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__0));
v___x_1480_ = l_Lean_stringToMessageData(v___x_1479_);
return v___x_1480_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(lean_object* v_cls_1481_, uint8_t v_collapsed_1482_, lean_object* v_tag_1483_, lean_object* v_opts_1484_, uint8_t v_clsEnabled_1485_, lean_object* v_oldTraces_1486_, lean_object* v_msg_1487_, lean_object* v_resStartStop_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_){
_start:
{
lean_object* v_fst_1501_; lean_object* v_snd_1502_; lean_object* v___y_1504_; lean_object* v___y_1505_; lean_object* v_data_1506_; lean_object* v_fst_1509_; lean_object* v_snd_1510_; lean_object* v___x_1511_; uint8_t v___x_1512_; lean_object* v___y_1514_; lean_object* v_a_1515_; uint8_t v___y_1530_; double v___y_1562_; 
v_fst_1501_ = lean_ctor_get(v_resStartStop_1488_, 0);
lean_inc(v_fst_1501_);
v_snd_1502_ = lean_ctor_get(v_resStartStop_1488_, 1);
lean_inc(v_snd_1502_);
lean_dec_ref(v_resStartStop_1488_);
v_fst_1509_ = lean_ctor_get(v_snd_1502_, 0);
lean_inc(v_fst_1509_);
v_snd_1510_ = lean_ctor_get(v_snd_1502_, 1);
lean_inc(v_snd_1510_);
lean_dec(v_snd_1502_);
v___x_1511_ = l_Lean_trace_profiler;
v___x_1512_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1484_, v___x_1511_);
if (v___x_1512_ == 0)
{
v___y_1530_ = v___x_1512_;
goto v___jp_1529_;
}
else
{
lean_object* v___x_1567_; uint8_t v___x_1568_; 
v___x_1567_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1568_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1484_, v___x_1567_);
if (v___x_1568_ == 0)
{
lean_object* v___x_1569_; lean_object* v___x_1570_; double v___x_1571_; double v___x_1572_; double v___x_1573_; 
v___x_1569_ = l_Lean_trace_profiler_threshold;
v___x_1570_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1484_, v___x_1569_);
v___x_1571_ = lean_float_of_nat(v___x_1570_);
lean_dec(v___x_1570_);
v___x_1572_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1573_ = lean_float_div(v___x_1571_, v___x_1572_);
v___y_1562_ = v___x_1573_;
goto v___jp_1561_;
}
else
{
lean_object* v___x_1574_; lean_object* v___x_1575_; double v___x_1576_; 
v___x_1574_ = l_Lean_trace_profiler_threshold;
v___x_1575_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1484_, v___x_1574_);
v___x_1576_ = lean_float_of_nat(v___x_1575_);
lean_dec(v___x_1575_);
v___y_1562_ = v___x_1576_;
goto v___jp_1561_;
}
}
v___jp_1503_:
{
lean_object* v___x_1507_; 
lean_inc(v___y_1504_);
v___x_1507_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(v_oldTraces_1486_, v_data_1506_, v___y_1504_, v___y_1505_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_);
if (lean_ptr_tag(v___x_1507_) == 0)
{
lean_object* v___x_1508_; 
lean_dec_ref_known(v___x_1507_, 1);
v___x_1508_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_fst_1501_);
return v___x_1508_;
}
else
{
lean_dec(v_fst_1501_);
return v___x_1507_;
}
}
v___jp_1513_:
{
uint8_t v_result_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; double v___x_1519_; lean_object* v_data_1520_; 
v_result_1516_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__6(v_fst_1501_);
v___x_1517_ = lean_box(v_result_1516_);
v___x_1518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1518_, 0, v___x_1517_);
v___x_1519_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1483_);
lean_inc_ref(v___x_1518_);
lean_inc(v_cls_1481_);
v_data_1520_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1520_, 0, v_cls_1481_);
lean_ctor_set(v_data_1520_, 1, v___x_1518_);
lean_ctor_set(v_data_1520_, 2, v_tag_1483_);
lean_ctor_set_float(v_data_1520_, sizeof(void*)*3, v___x_1519_);
lean_ctor_set_float(v_data_1520_, sizeof(void*)*3 + 8, v___x_1519_);
lean_ctor_set_uint8(v_data_1520_, sizeof(void*)*3 + 16, v_collapsed_1482_);
if (v___x_1512_ == 0)
{
lean_dec_ref_known(v___x_1518_, 1);
lean_dec(v_snd_1510_);
lean_dec(v_fst_1509_);
lean_dec_ref(v_tag_1483_);
lean_dec(v_cls_1481_);
v___y_1504_ = v___y_1514_;
v___y_1505_ = v_a_1515_;
v_data_1506_ = v_data_1520_;
goto v___jp_1503_;
}
else
{
lean_object* v_data_1521_; double v___x_1522_; double v___x_1523_; 
lean_dec_ref_known(v_data_1520_, 3);
v_data_1521_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1521_, 0, v_cls_1481_);
lean_ctor_set(v_data_1521_, 1, v___x_1518_);
lean_ctor_set(v_data_1521_, 2, v_tag_1483_);
v___x_1522_ = lean_unbox_float(v_fst_1509_);
lean_dec(v_fst_1509_);
lean_ctor_set_float(v_data_1521_, sizeof(void*)*3, v___x_1522_);
v___x_1523_ = lean_unbox_float(v_snd_1510_);
lean_dec(v_snd_1510_);
lean_ctor_set_float(v_data_1521_, sizeof(void*)*3 + 8, v___x_1523_);
lean_ctor_set_uint8(v_data_1521_, sizeof(void*)*3 + 16, v_collapsed_1482_);
v___y_1504_ = v___y_1514_;
v___y_1505_ = v_a_1515_;
v_data_1506_ = v_data_1521_;
goto v___jp_1503_;
}
}
v___jp_1524_:
{
lean_object* v_ref_1525_; lean_object* v___x_1526_; 
v_ref_1525_ = lean_ctor_get(v___y_1498_, 2);
lean_inc(v___y_1499_);
lean_inc_ref(v___y_1498_);
lean_inc(v___y_1497_);
lean_inc_ref(v___y_1496_);
lean_inc(v___y_1495_);
lean_inc_ref(v___y_1494_);
lean_inc(v___y_1493_);
lean_inc_ref(v___y_1492_);
lean_inc(v___y_1491_);
lean_inc(v___y_1490_);
lean_inc_ref(v___y_1489_);
lean_inc(v_fst_1501_);
v___x_1526_ = lean_apply_13(v_msg_1487_, v_fst_1501_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, lean_box(0));
if (lean_ptr_tag(v___x_1526_) == 0)
{
lean_object* v_a_1527_; 
v_a_1527_ = lean_ctor_get(v___x_1526_, 0);
lean_inc(v_a_1527_);
lean_dec_ref_known(v___x_1526_, 1);
v___y_1514_ = v_ref_1525_;
v_a_1515_ = v_a_1527_;
goto v___jp_1513_;
}
else
{
lean_object* v___x_1528_; 
lean_dec_ref_known(v___x_1526_, 1);
v___x_1528_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1);
v___y_1514_ = v_ref_1525_;
v_a_1515_ = v___x_1528_;
goto v___jp_1513_;
}
}
v___jp_1529_:
{
if (v_clsEnabled_1485_ == 0)
{
if (v___y_1530_ == 0)
{
lean_object* v___x_1531_; lean_object* v_traceState_1532_; lean_object* v_env_1533_; lean_object* v_nextMacroScope_1534_; lean_object* v_ngen_1535_; lean_object* v_auxDeclNGen_1536_; lean_object* v_cache_1537_; lean_object* v_recordedDeps_1538_; lean_object* v_messages_1539_; lean_object* v_infoState_1540_; lean_object* v_snapshotTasks_1541_; lean_object* v___x_1543_; uint8_t v_isShared_1544_; uint8_t v_isSharedCheck_1560_; 
lean_dec(v_snd_1510_);
lean_dec(v_fst_1509_);
lean_dec_ref(v_msg_1487_);
lean_dec_ref(v_tag_1483_);
lean_dec(v_cls_1481_);
v___x_1531_ = lean_st_ref_take(v___y_1499_);
v_traceState_1532_ = lean_ctor_get(v___x_1531_, 4);
v_env_1533_ = lean_ctor_get(v___x_1531_, 0);
v_nextMacroScope_1534_ = lean_ctor_get(v___x_1531_, 1);
v_ngen_1535_ = lean_ctor_get(v___x_1531_, 2);
v_auxDeclNGen_1536_ = lean_ctor_get(v___x_1531_, 3);
v_cache_1537_ = lean_ctor_get(v___x_1531_, 5);
v_recordedDeps_1538_ = lean_ctor_get(v___x_1531_, 6);
v_messages_1539_ = lean_ctor_get(v___x_1531_, 7);
v_infoState_1540_ = lean_ctor_get(v___x_1531_, 8);
v_snapshotTasks_1541_ = lean_ctor_get(v___x_1531_, 9);
v_isSharedCheck_1560_ = !lean_is_exclusive(v___x_1531_);
if (v_isSharedCheck_1560_ == 0)
{
v___x_1543_ = v___x_1531_;
v_isShared_1544_ = v_isSharedCheck_1560_;
goto v_resetjp_1542_;
}
else
{
lean_inc(v_snapshotTasks_1541_);
lean_inc(v_infoState_1540_);
lean_inc(v_messages_1539_);
lean_inc(v_recordedDeps_1538_);
lean_inc(v_cache_1537_);
lean_inc(v_traceState_1532_);
lean_inc(v_auxDeclNGen_1536_);
lean_inc(v_ngen_1535_);
lean_inc(v_nextMacroScope_1534_);
lean_inc(v_env_1533_);
lean_dec(v___x_1531_);
v___x_1543_ = lean_box(0);
v_isShared_1544_ = v_isSharedCheck_1560_;
goto v_resetjp_1542_;
}
v_resetjp_1542_:
{
uint64_t v_tid_1545_; lean_object* v_traces_1546_; lean_object* v___x_1548_; uint8_t v_isShared_1549_; uint8_t v_isSharedCheck_1559_; 
v_tid_1545_ = lean_ctor_get_uint64(v_traceState_1532_, sizeof(void*)*1);
v_traces_1546_ = lean_ctor_get(v_traceState_1532_, 0);
v_isSharedCheck_1559_ = !lean_is_exclusive(v_traceState_1532_);
if (v_isSharedCheck_1559_ == 0)
{
v___x_1548_ = v_traceState_1532_;
v_isShared_1549_ = v_isSharedCheck_1559_;
goto v_resetjp_1547_;
}
else
{
lean_inc(v_traces_1546_);
lean_dec(v_traceState_1532_);
v___x_1548_ = lean_box(0);
v_isShared_1549_ = v_isSharedCheck_1559_;
goto v_resetjp_1547_;
}
v_resetjp_1547_:
{
lean_object* v___x_1550_; lean_object* v___x_1552_; 
v___x_1550_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1486_, v_traces_1546_);
lean_dec_ref(v_traces_1546_);
if (v_isShared_1549_ == 0)
{
lean_ctor_set(v___x_1548_, 0, v___x_1550_);
v___x_1552_ = v___x_1548_;
goto v_reusejp_1551_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v___x_1550_);
lean_ctor_set_uint64(v_reuseFailAlloc_1558_, sizeof(void*)*1, v_tid_1545_);
v___x_1552_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1551_;
}
v_reusejp_1551_:
{
lean_object* v___x_1554_; 
if (v_isShared_1544_ == 0)
{
lean_ctor_set(v___x_1543_, 4, v___x_1552_);
v___x_1554_ = v___x_1543_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1557_; 
v_reuseFailAlloc_1557_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1557_, 0, v_env_1533_);
lean_ctor_set(v_reuseFailAlloc_1557_, 1, v_nextMacroScope_1534_);
lean_ctor_set(v_reuseFailAlloc_1557_, 2, v_ngen_1535_);
lean_ctor_set(v_reuseFailAlloc_1557_, 3, v_auxDeclNGen_1536_);
lean_ctor_set(v_reuseFailAlloc_1557_, 4, v___x_1552_);
lean_ctor_set(v_reuseFailAlloc_1557_, 5, v_cache_1537_);
lean_ctor_set(v_reuseFailAlloc_1557_, 6, v_recordedDeps_1538_);
lean_ctor_set(v_reuseFailAlloc_1557_, 7, v_messages_1539_);
lean_ctor_set(v_reuseFailAlloc_1557_, 8, v_infoState_1540_);
lean_ctor_set(v_reuseFailAlloc_1557_, 9, v_snapshotTasks_1541_);
v___x_1554_ = v_reuseFailAlloc_1557_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
lean_object* v___x_1555_; lean_object* v___x_1556_; 
v___x_1555_ = lean_st_ref_put(v___y_1499_, v___x_1554_);
v___x_1556_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_fst_1501_);
return v___x_1556_;
}
}
}
}
}
else
{
goto v___jp_1524_;
}
}
else
{
goto v___jp_1524_;
}
}
v___jp_1561_:
{
double v___x_1563_; double v___x_1564_; double v___x_1565_; uint8_t v___x_1566_; 
v___x_1563_ = lean_unbox_float(v_snd_1510_);
v___x_1564_ = lean_unbox_float(v_fst_1509_);
v___x_1565_ = lean_float_sub(v___x_1563_, v___x_1564_);
v___x_1566_ = lean_float_decLt(v___y_1562_, v___x_1565_);
v___y_1530_ = v___x_1566_;
goto v___jp_1529_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___boxed(lean_object** _args){
lean_object* v_cls_1577_ = _args[0];
lean_object* v_collapsed_1578_ = _args[1];
lean_object* v_tag_1579_ = _args[2];
lean_object* v_opts_1580_ = _args[3];
lean_object* v_clsEnabled_1581_ = _args[4];
lean_object* v_oldTraces_1582_ = _args[5];
lean_object* v_msg_1583_ = _args[6];
lean_object* v_resStartStop_1584_ = _args[7];
lean_object* v___y_1585_ = _args[8];
lean_object* v___y_1586_ = _args[9];
lean_object* v___y_1587_ = _args[10];
lean_object* v___y_1588_ = _args[11];
lean_object* v___y_1589_ = _args[12];
lean_object* v___y_1590_ = _args[13];
lean_object* v___y_1591_ = _args[14];
lean_object* v___y_1592_ = _args[15];
lean_object* v___y_1593_ = _args[16];
lean_object* v___y_1594_ = _args[17];
lean_object* v___y_1595_ = _args[18];
lean_object* v___y_1596_ = _args[19];
_start:
{
uint8_t v_collapsed_boxed_1597_; uint8_t v_clsEnabled_boxed_1598_; lean_object* v_res_1599_; 
v_collapsed_boxed_1597_ = lean_unbox(v_collapsed_1578_);
v_clsEnabled_boxed_1598_ = lean_unbox(v_clsEnabled_1581_);
v_res_1599_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(v_cls_1577_, v_collapsed_boxed_1597_, v_tag_1579_, v_opts_1580_, v_clsEnabled_boxed_1598_, v_oldTraces_1582_, v_msg_1583_, v_resStartStop_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_);
lean_dec(v___y_1595_);
lean_dec_ref(v___y_1594_);
lean_dec(v___y_1593_);
lean_dec_ref(v___y_1592_);
lean_dec(v___y_1591_);
lean_dec_ref(v___y_1590_);
lean_dec(v___y_1589_);
lean_dec_ref(v___y_1588_);
lean_dec(v___y_1587_);
lean_dec(v___y_1586_);
lean_dec_ref(v___y_1585_);
lean_dec_ref(v_opts_1580_);
return v_res_1599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers(lean_object* v_a_1603_, lean_object* v_a_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_, lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_, lean_object* v_a_1613_){
_start:
{
lean_object* v___f_1615_; lean_object* v___x_1616_; lean_object* v_eprBvProblem_1617_; lean_object* v_sortInfo_1618_; lean_object* v_sortMap_1619_; lean_object* v_predInfo_1620_; lean_object* v_funInfo_1621_; lean_object* v_groundFacts_1622_; lean_object* v_quantifiedFacts_1623_; lean_object* v_introduced_1624_; lean_object* v___x_1626_; uint8_t v_isShared_1627_; uint8_t v_isSharedCheck_1775_; 
v___f_1615_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__0));
v___x_1616_ = lean_st_ref_get(v_a_1604_);
v_eprBvProblem_1617_ = lean_ctor_get(v___x_1616_, 4);
lean_inc_ref(v_eprBvProblem_1617_);
lean_dec(v___x_1616_);
v_sortInfo_1618_ = lean_ctor_get(v_eprBvProblem_1617_, 0);
v_sortMap_1619_ = lean_ctor_get(v_eprBvProblem_1617_, 1);
v_predInfo_1620_ = lean_ctor_get(v_eprBvProblem_1617_, 2);
v_funInfo_1621_ = lean_ctor_get(v_eprBvProblem_1617_, 3);
v_groundFacts_1622_ = lean_ctor_get(v_eprBvProblem_1617_, 4);
v_quantifiedFacts_1623_ = lean_ctor_get(v_eprBvProblem_1617_, 5);
v_introduced_1624_ = lean_ctor_get(v_eprBvProblem_1617_, 6);
v_isSharedCheck_1775_ = !lean_is_exclusive(v_eprBvProblem_1617_);
if (v_isSharedCheck_1775_ == 0)
{
v___x_1626_ = v_eprBvProblem_1617_;
v_isShared_1627_ = v_isSharedCheck_1775_;
goto v_resetjp_1625_;
}
else
{
lean_inc(v_introduced_1624_);
lean_inc(v_quantifiedFacts_1623_);
lean_inc(v_groundFacts_1622_);
lean_inc(v_funInfo_1621_);
lean_inc(v_predInfo_1620_);
lean_inc(v_sortMap_1619_);
lean_inc(v_sortInfo_1618_);
lean_dec(v_eprBvProblem_1617_);
v___x_1626_ = lean_box(0);
v_isShared_1627_ = v_isSharedCheck_1775_;
goto v_resetjp_1625_;
}
v_resetjp_1625_:
{
lean_object* v_facts_1629_; lean_object* v___y_1630_; lean_object* v___x_1651_; lean_object* v___x_1652_; uint8_t v___x_1653_; 
v___x_1651_ = lean_array_get_size(v_quantifiedFacts_1623_);
v___x_1652_ = lean_unsigned_to_nat(0u);
v___x_1653_ = lean_nat_dec_eq(v___x_1651_, v___x_1652_);
if (v___x_1653_ == 0)
{
lean_object* v_toCold_1654_; lean_object* v_options_1655_; lean_object* v_inheritedTraceOptions_1656_; uint8_t v_hasTrace_1657_; lean_object* v___f_1658_; 
v_toCold_1654_ = lean_ctor_get(v_a_1612_, 0);
v_options_1655_ = lean_ctor_get(v_toCold_1654_, 2);
v_inheritedTraceOptions_1656_ = lean_ctor_get(v_toCold_1654_, 11);
v_hasTrace_1657_ = lean_ctor_get_uint8(v_options_1655_, sizeof(void*)*1);
v___f_1658_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___lam__1___boxed), 17, 1);
lean_closure_set(v___f_1658_, 0, v_quantifiedFacts_1623_);
if (v_hasTrace_1657_ == 0)
{
lean_object* v___x_1659_; 
v___x_1659_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v___f_1658_, v_a_1603_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_);
if (lean_ptr_tag(v___x_1659_) == 0)
{
lean_object* v_a_1660_; 
v_a_1660_ = lean_ctor_get(v___x_1659_, 0);
lean_inc(v_a_1660_);
lean_dec_ref_known(v___x_1659_, 1);
v_facts_1629_ = v_a_1660_;
v___y_1630_ = v_a_1604_;
goto v___jp_1628_;
}
else
{
lean_object* v_a_1661_; lean_object* v___x_1663_; uint8_t v_isShared_1664_; uint8_t v_isSharedCheck_1668_; 
lean_del_object(v___x_1626_);
lean_dec_ref(v_introduced_1624_);
lean_dec_ref(v_groundFacts_1622_);
lean_dec_ref(v_funInfo_1621_);
lean_dec_ref(v_predInfo_1620_);
lean_dec_ref(v_sortMap_1619_);
lean_dec_ref(v_sortInfo_1618_);
v_a_1661_ = lean_ctor_get(v___x_1659_, 0);
v_isSharedCheck_1668_ = !lean_is_exclusive(v___x_1659_);
if (v_isSharedCheck_1668_ == 0)
{
v___x_1663_ = v___x_1659_;
v_isShared_1664_ = v_isSharedCheck_1668_;
goto v_resetjp_1662_;
}
else
{
lean_inc(v_a_1661_);
lean_dec(v___x_1659_);
v___x_1663_ = lean_box(0);
v_isShared_1664_ = v_isSharedCheck_1668_;
goto v_resetjp_1662_;
}
v_resetjp_1662_:
{
lean_object* v___x_1666_; 
if (v_isShared_1664_ == 0)
{
v___x_1666_ = v___x_1663_;
goto v_reusejp_1665_;
}
else
{
lean_object* v_reuseFailAlloc_1667_; 
v_reuseFailAlloc_1667_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1667_, 0, v_a_1661_);
v___x_1666_ = v_reuseFailAlloc_1667_;
goto v_reusejp_1665_;
}
v_reusejp_1665_:
{
return v___x_1666_;
}
}
}
}
else
{
lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; uint8_t v___x_1672_; lean_object* v___y_1674_; lean_object* v___y_1675_; lean_object* v_a_1676_; lean_object* v___y_1689_; lean_object* v___y_1690_; lean_object* v_a_1691_; 
v___x_1669_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__8));
v___x_1670_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_1671_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__11);
v___x_1672_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1656_, v_options_1655_, v___x_1671_);
if (v___x_1672_ == 0)
{
lean_object* v___x_1761_; uint8_t v___x_1762_; 
v___x_1761_ = l_Lean_trace_profiler;
v___x_1762_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_1655_, v___x_1761_);
if (v___x_1762_ == 0)
{
lean_object* v___x_1763_; 
v___x_1763_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v___f_1658_, v_a_1603_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_);
if (lean_ptr_tag(v___x_1763_) == 0)
{
lean_object* v_a_1764_; 
v_a_1764_ = lean_ctor_get(v___x_1763_, 0);
lean_inc(v_a_1764_);
lean_dec_ref_known(v___x_1763_, 1);
v_facts_1629_ = v_a_1764_;
v___y_1630_ = v_a_1604_;
goto v___jp_1628_;
}
else
{
lean_object* v_a_1765_; lean_object* v___x_1767_; uint8_t v_isShared_1768_; uint8_t v_isSharedCheck_1772_; 
lean_del_object(v___x_1626_);
lean_dec_ref(v_introduced_1624_);
lean_dec_ref(v_groundFacts_1622_);
lean_dec_ref(v_funInfo_1621_);
lean_dec_ref(v_predInfo_1620_);
lean_dec_ref(v_sortMap_1619_);
lean_dec_ref(v_sortInfo_1618_);
v_a_1765_ = lean_ctor_get(v___x_1763_, 0);
v_isSharedCheck_1772_ = !lean_is_exclusive(v___x_1763_);
if (v_isSharedCheck_1772_ == 0)
{
v___x_1767_ = v___x_1763_;
v_isShared_1768_ = v_isSharedCheck_1772_;
goto v_resetjp_1766_;
}
else
{
lean_inc(v_a_1765_);
lean_dec(v___x_1763_);
v___x_1767_ = lean_box(0);
v_isShared_1768_ = v_isSharedCheck_1772_;
goto v_resetjp_1766_;
}
v_resetjp_1766_:
{
lean_object* v___x_1770_; 
if (v_isShared_1768_ == 0)
{
v___x_1770_ = v___x_1767_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v_a_1765_);
v___x_1770_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
return v___x_1770_;
}
}
}
}
else
{
lean_del_object(v___x_1626_);
goto v___jp_1700_;
}
}
else
{
lean_del_object(v___x_1626_);
goto v___jp_1700_;
}
v___jp_1673_:
{
lean_object* v___x_1677_; double v___x_1678_; double v___x_1679_; double v___x_1680_; double v___x_1681_; double v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; 
v___x_1677_ = lean_io_mono_nanos_now();
v___x_1678_ = lean_float_of_nat(v___y_1675_);
lean_dec(v___y_1675_);
v___x_1679_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1680_ = lean_float_div(v___x_1678_, v___x_1679_);
v___x_1681_ = lean_float_of_nat(v___x_1677_);
lean_dec(v___x_1677_);
v___x_1682_ = lean_float_div(v___x_1681_, v___x_1679_);
v___x_1683_ = lean_box_float(v___x_1680_);
v___x_1684_ = lean_box_float(v___x_1682_);
v___x_1685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1683_);
lean_ctor_set(v___x_1685_, 1, v___x_1684_);
v___x_1686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1686_, 0, v_a_1676_);
lean_ctor_set(v___x_1686_, 1, v___x_1685_);
v___x_1687_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(v___x_1669_, v_hasTrace_1657_, v___x_1670_, v_options_1655_, v___x_1672_, v___y_1674_, v___f_1615_, v___x_1686_, v_a_1603_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_);
return v___x_1687_;
}
v___jp_1688_:
{
lean_object* v___x_1692_; double v___x_1693_; double v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; 
v___x_1692_ = lean_io_get_num_heartbeats();
v___x_1693_ = lean_float_of_nat(v___y_1689_);
lean_dec(v___y_1689_);
v___x_1694_ = lean_float_of_nat(v___x_1692_);
lean_dec(v___x_1692_);
v___x_1695_ = lean_box_float(v___x_1693_);
v___x_1696_ = lean_box_float(v___x_1694_);
v___x_1697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1697_, 0, v___x_1695_);
lean_ctor_set(v___x_1697_, 1, v___x_1696_);
v___x_1698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1698_, 0, v_a_1691_);
lean_ctor_set(v___x_1698_, 1, v___x_1697_);
v___x_1699_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3(v___x_1669_, v_hasTrace_1657_, v___x_1670_, v_options_1655_, v___x_1672_, v___y_1690_, v___f_1615_, v___x_1698_, v_a_1603_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_);
return v___x_1699_;
}
v___jp_1700_:
{
lean_object* v___x_1701_; lean_object* v_a_1702_; lean_object* v___x_1703_; uint8_t v___x_1704_; 
v___x_1701_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v_a_1613_);
v_a_1702_ = lean_ctor_get(v___x_1701_, 0);
lean_inc(v_a_1702_);
lean_dec_ref(v___x_1701_);
v___x_1703_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1704_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_1655_, v___x_1703_);
if (v___x_1704_ == 0)
{
lean_object* v___x_1705_; lean_object* v___x_1706_; 
v___x_1705_ = lean_io_mono_nanos_now();
v___x_1706_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v___f_1658_, v_a_1603_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_);
if (lean_ptr_tag(v___x_1706_) == 0)
{
lean_object* v_a_1707_; lean_object* v___x_1708_; lean_object* v_caches_1709_; lean_object* v_typeAnalysis_1710_; lean_object* v_target_1711_; lean_object* v_hypotheses_1712_; uint8_t v_didChange_1713_; lean_object* v___x_1715_; uint8_t v_isShared_1716_; uint8_t v_isSharedCheck_1723_; 
v_a_1707_ = lean_ctor_get(v___x_1706_, 0);
lean_inc(v_a_1707_);
lean_dec_ref_known(v___x_1706_, 1);
v___x_1708_ = lean_st_ref_take(v_a_1604_);
v_caches_1709_ = lean_ctor_get(v___x_1708_, 0);
v_typeAnalysis_1710_ = lean_ctor_get(v___x_1708_, 1);
v_target_1711_ = lean_ctor_get(v___x_1708_, 2);
v_hypotheses_1712_ = lean_ctor_get(v___x_1708_, 3);
v_didChange_1713_ = lean_ctor_get_uint8(v___x_1708_, sizeof(void*)*5);
v_isSharedCheck_1723_ = !lean_is_exclusive(v___x_1708_);
if (v_isSharedCheck_1723_ == 0)
{
lean_object* v_unused_1724_; 
v_unused_1724_ = lean_ctor_get(v___x_1708_, 4);
lean_dec(v_unused_1724_);
v___x_1715_ = v___x_1708_;
v_isShared_1716_ = v_isSharedCheck_1723_;
goto v_resetjp_1714_;
}
else
{
lean_inc(v_hypotheses_1712_);
lean_inc(v_target_1711_);
lean_inc(v_typeAnalysis_1710_);
lean_inc(v_caches_1709_);
lean_dec(v___x_1708_);
v___x_1715_ = lean_box(0);
v_isShared_1716_ = v_isSharedCheck_1723_;
goto v_resetjp_1714_;
}
v_resetjp_1714_:
{
lean_object* v___x_1717_; lean_object* v___x_1719_; 
v___x_1717_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1717_, 0, v_sortInfo_1618_);
lean_ctor_set(v___x_1717_, 1, v_sortMap_1619_);
lean_ctor_set(v___x_1717_, 2, v_predInfo_1620_);
lean_ctor_set(v___x_1717_, 3, v_funInfo_1621_);
lean_ctor_set(v___x_1717_, 4, v_groundFacts_1622_);
lean_ctor_set(v___x_1717_, 5, v_a_1707_);
lean_ctor_set(v___x_1717_, 6, v_introduced_1624_);
if (v_isShared_1716_ == 0)
{
lean_ctor_set(v___x_1715_, 4, v___x_1717_);
v___x_1719_ = v___x_1715_;
goto v_reusejp_1718_;
}
else
{
lean_object* v_reuseFailAlloc_1722_; 
v_reuseFailAlloc_1722_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1722_, 0, v_caches_1709_);
lean_ctor_set(v_reuseFailAlloc_1722_, 1, v_typeAnalysis_1710_);
lean_ctor_set(v_reuseFailAlloc_1722_, 2, v_target_1711_);
lean_ctor_set(v_reuseFailAlloc_1722_, 3, v_hypotheses_1712_);
lean_ctor_set(v_reuseFailAlloc_1722_, 4, v___x_1717_);
lean_ctor_set_uint8(v_reuseFailAlloc_1722_, sizeof(void*)*5, v_didChange_1713_);
v___x_1719_ = v_reuseFailAlloc_1722_;
goto v_reusejp_1718_;
}
v_reusejp_1718_:
{
lean_object* v___x_1720_; lean_object* v___x_1721_; 
v___x_1720_ = lean_st_ref_put(v_a_1604_, v___x_1719_);
v___x_1721_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1));
v___y_1674_ = v_a_1702_;
v___y_1675_ = v___x_1705_;
v_a_1676_ = v___x_1721_;
goto v___jp_1673_;
}
}
}
else
{
lean_object* v_a_1725_; lean_object* v___x_1727_; uint8_t v_isShared_1728_; uint8_t v_isSharedCheck_1732_; 
lean_dec_ref(v_introduced_1624_);
lean_dec_ref(v_groundFacts_1622_);
lean_dec_ref(v_funInfo_1621_);
lean_dec_ref(v_predInfo_1620_);
lean_dec_ref(v_sortMap_1619_);
lean_dec_ref(v_sortInfo_1618_);
v_a_1725_ = lean_ctor_get(v___x_1706_, 0);
v_isSharedCheck_1732_ = !lean_is_exclusive(v___x_1706_);
if (v_isSharedCheck_1732_ == 0)
{
v___x_1727_ = v___x_1706_;
v_isShared_1728_ = v_isSharedCheck_1732_;
goto v_resetjp_1726_;
}
else
{
lean_inc(v_a_1725_);
lean_dec(v___x_1706_);
v___x_1727_ = lean_box(0);
v_isShared_1728_ = v_isSharedCheck_1732_;
goto v_resetjp_1726_;
}
v_resetjp_1726_:
{
lean_object* v___x_1730_; 
if (v_isShared_1728_ == 0)
{
lean_ctor_set_tag(v___x_1727_, 0);
v___x_1730_ = v___x_1727_;
goto v_reusejp_1729_;
}
else
{
lean_object* v_reuseFailAlloc_1731_; 
v_reuseFailAlloc_1731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1731_, 0, v_a_1725_);
v___x_1730_ = v_reuseFailAlloc_1731_;
goto v_reusejp_1729_;
}
v_reusejp_1729_:
{
v___y_1674_ = v_a_1702_;
v___y_1675_ = v___x_1705_;
v_a_1676_ = v___x_1730_;
goto v___jp_1673_;
}
}
}
}
else
{
lean_object* v___x_1733_; lean_object* v___x_1734_; 
v___x_1733_ = lean_io_get_num_heartbeats();
v___x_1734_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v___f_1658_, v_a_1603_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_);
if (lean_ptr_tag(v___x_1734_) == 0)
{
lean_object* v_a_1735_; lean_object* v___x_1736_; lean_object* v_caches_1737_; lean_object* v_typeAnalysis_1738_; lean_object* v_target_1739_; lean_object* v_hypotheses_1740_; uint8_t v_didChange_1741_; lean_object* v___x_1743_; uint8_t v_isShared_1744_; uint8_t v_isSharedCheck_1751_; 
v_a_1735_ = lean_ctor_get(v___x_1734_, 0);
lean_inc(v_a_1735_);
lean_dec_ref_known(v___x_1734_, 1);
v___x_1736_ = lean_st_ref_take(v_a_1604_);
v_caches_1737_ = lean_ctor_get(v___x_1736_, 0);
v_typeAnalysis_1738_ = lean_ctor_get(v___x_1736_, 1);
v_target_1739_ = lean_ctor_get(v___x_1736_, 2);
v_hypotheses_1740_ = lean_ctor_get(v___x_1736_, 3);
v_didChange_1741_ = lean_ctor_get_uint8(v___x_1736_, sizeof(void*)*5);
v_isSharedCheck_1751_ = !lean_is_exclusive(v___x_1736_);
if (v_isSharedCheck_1751_ == 0)
{
lean_object* v_unused_1752_; 
v_unused_1752_ = lean_ctor_get(v___x_1736_, 4);
lean_dec(v_unused_1752_);
v___x_1743_ = v___x_1736_;
v_isShared_1744_ = v_isSharedCheck_1751_;
goto v_resetjp_1742_;
}
else
{
lean_inc(v_hypotheses_1740_);
lean_inc(v_target_1739_);
lean_inc(v_typeAnalysis_1738_);
lean_inc(v_caches_1737_);
lean_dec(v___x_1736_);
v___x_1743_ = lean_box(0);
v_isShared_1744_ = v_isSharedCheck_1751_;
goto v_resetjp_1742_;
}
v_resetjp_1742_:
{
lean_object* v___x_1745_; lean_object* v___x_1747_; 
v___x_1745_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1745_, 0, v_sortInfo_1618_);
lean_ctor_set(v___x_1745_, 1, v_sortMap_1619_);
lean_ctor_set(v___x_1745_, 2, v_predInfo_1620_);
lean_ctor_set(v___x_1745_, 3, v_funInfo_1621_);
lean_ctor_set(v___x_1745_, 4, v_groundFacts_1622_);
lean_ctor_set(v___x_1745_, 5, v_a_1735_);
lean_ctor_set(v___x_1745_, 6, v_introduced_1624_);
if (v_isShared_1744_ == 0)
{
lean_ctor_set(v___x_1743_, 4, v___x_1745_);
v___x_1747_ = v___x_1743_;
goto v_reusejp_1746_;
}
else
{
lean_object* v_reuseFailAlloc_1750_; 
v_reuseFailAlloc_1750_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1750_, 0, v_caches_1737_);
lean_ctor_set(v_reuseFailAlloc_1750_, 1, v_typeAnalysis_1738_);
lean_ctor_set(v_reuseFailAlloc_1750_, 2, v_target_1739_);
lean_ctor_set(v_reuseFailAlloc_1750_, 3, v_hypotheses_1740_);
lean_ctor_set(v_reuseFailAlloc_1750_, 4, v___x_1745_);
lean_ctor_set_uint8(v_reuseFailAlloc_1750_, sizeof(void*)*5, v_didChange_1741_);
v___x_1747_ = v_reuseFailAlloc_1750_;
goto v_reusejp_1746_;
}
v_reusejp_1746_:
{
lean_object* v___x_1748_; lean_object* v___x_1749_; 
v___x_1748_ = lean_st_ref_put(v_a_1604_, v___x_1747_);
v___x_1749_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___closed__1));
v___y_1689_ = v___x_1733_;
v___y_1690_ = v_a_1702_;
v_a_1691_ = v___x_1749_;
goto v___jp_1688_;
}
}
}
else
{
lean_object* v_a_1753_; lean_object* v___x_1755_; uint8_t v_isShared_1756_; uint8_t v_isSharedCheck_1760_; 
lean_dec_ref(v_introduced_1624_);
lean_dec_ref(v_groundFacts_1622_);
lean_dec_ref(v_funInfo_1621_);
lean_dec_ref(v_predInfo_1620_);
lean_dec_ref(v_sortMap_1619_);
lean_dec_ref(v_sortInfo_1618_);
v_a_1753_ = lean_ctor_get(v___x_1734_, 0);
v_isSharedCheck_1760_ = !lean_is_exclusive(v___x_1734_);
if (v_isSharedCheck_1760_ == 0)
{
v___x_1755_ = v___x_1734_;
v_isShared_1756_ = v_isSharedCheck_1760_;
goto v_resetjp_1754_;
}
else
{
lean_inc(v_a_1753_);
lean_dec(v___x_1734_);
v___x_1755_ = lean_box(0);
v_isShared_1756_ = v_isSharedCheck_1760_;
goto v_resetjp_1754_;
}
v_resetjp_1754_:
{
lean_object* v___x_1758_; 
if (v_isShared_1756_ == 0)
{
lean_ctor_set_tag(v___x_1755_, 0);
v___x_1758_ = v___x_1755_;
goto v_reusejp_1757_;
}
else
{
lean_object* v_reuseFailAlloc_1759_; 
v_reuseFailAlloc_1759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1759_, 0, v_a_1753_);
v___x_1758_ = v_reuseFailAlloc_1759_;
goto v_reusejp_1757_;
}
v_reusejp_1757_:
{
v___y_1689_ = v___x_1733_;
v___y_1690_ = v_a_1702_;
v_a_1691_ = v___x_1758_;
goto v___jp_1688_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1773_; lean_object* v___x_1774_; 
lean_del_object(v___x_1626_);
lean_dec_ref(v_introduced_1624_);
lean_dec_ref(v_quantifiedFacts_1623_);
lean_dec_ref(v_groundFacts_1622_);
lean_dec_ref(v_funInfo_1621_);
lean_dec_ref(v_predInfo_1620_);
lean_dec_ref(v_sortMap_1619_);
lean_dec_ref(v_sortInfo_1618_);
v___x_1773_ = lean_box(0);
v___x_1774_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1774_, 0, v___x_1773_);
return v___x_1774_;
}
v___jp_1628_:
{
lean_object* v___x_1631_; lean_object* v_caches_1632_; lean_object* v_typeAnalysis_1633_; lean_object* v_target_1634_; lean_object* v_hypotheses_1635_; uint8_t v_didChange_1636_; lean_object* v___x_1638_; uint8_t v_isShared_1639_; uint8_t v_isSharedCheck_1649_; 
v___x_1631_ = lean_st_ref_take(v___y_1630_);
v_caches_1632_ = lean_ctor_get(v___x_1631_, 0);
v_typeAnalysis_1633_ = lean_ctor_get(v___x_1631_, 1);
v_target_1634_ = lean_ctor_get(v___x_1631_, 2);
v_hypotheses_1635_ = lean_ctor_get(v___x_1631_, 3);
v_didChange_1636_ = lean_ctor_get_uint8(v___x_1631_, sizeof(void*)*5);
v_isSharedCheck_1649_ = !lean_is_exclusive(v___x_1631_);
if (v_isSharedCheck_1649_ == 0)
{
lean_object* v_unused_1650_; 
v_unused_1650_ = lean_ctor_get(v___x_1631_, 4);
lean_dec(v_unused_1650_);
v___x_1638_ = v___x_1631_;
v_isShared_1639_ = v_isSharedCheck_1649_;
goto v_resetjp_1637_;
}
else
{
lean_inc(v_hypotheses_1635_);
lean_inc(v_target_1634_);
lean_inc(v_typeAnalysis_1633_);
lean_inc(v_caches_1632_);
lean_dec(v___x_1631_);
v___x_1638_ = lean_box(0);
v_isShared_1639_ = v_isSharedCheck_1649_;
goto v_resetjp_1637_;
}
v_resetjp_1637_:
{
lean_object* v___x_1640_; lean_object* v___x_1642_; 
v___x_1640_ = lean_box(0);
if (v_isShared_1627_ == 0)
{
lean_ctor_set(v___x_1626_, 5, v_facts_1629_);
v___x_1642_ = v___x_1626_;
goto v_reusejp_1641_;
}
else
{
lean_object* v_reuseFailAlloc_1648_; 
v_reuseFailAlloc_1648_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_1648_, 0, v_sortInfo_1618_);
lean_ctor_set(v_reuseFailAlloc_1648_, 1, v_sortMap_1619_);
lean_ctor_set(v_reuseFailAlloc_1648_, 2, v_predInfo_1620_);
lean_ctor_set(v_reuseFailAlloc_1648_, 3, v_funInfo_1621_);
lean_ctor_set(v_reuseFailAlloc_1648_, 4, v_groundFacts_1622_);
lean_ctor_set(v_reuseFailAlloc_1648_, 5, v_facts_1629_);
lean_ctor_set(v_reuseFailAlloc_1648_, 6, v_introduced_1624_);
v___x_1642_ = v_reuseFailAlloc_1648_;
goto v_reusejp_1641_;
}
v_reusejp_1641_:
{
lean_object* v___x_1644_; 
if (v_isShared_1639_ == 0)
{
lean_ctor_set(v___x_1638_, 4, v___x_1642_);
v___x_1644_ = v___x_1638_;
goto v_reusejp_1643_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v_caches_1632_);
lean_ctor_set(v_reuseFailAlloc_1647_, 1, v_typeAnalysis_1633_);
lean_ctor_set(v_reuseFailAlloc_1647_, 2, v_target_1634_);
lean_ctor_set(v_reuseFailAlloc_1647_, 3, v_hypotheses_1635_);
lean_ctor_set(v_reuseFailAlloc_1647_, 4, v___x_1642_);
lean_ctor_set_uint8(v_reuseFailAlloc_1647_, sizeof(void*)*5, v_didChange_1636_);
v___x_1644_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1643_;
}
v_reusejp_1643_:
{
lean_object* v___x_1645_; lean_object* v___x_1646_; 
v___x_1645_ = lean_st_ref_put(v___y_1630_, v___x_1644_);
v___x_1646_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1646_, 0, v___x_1640_);
return v___x_1646_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers___boxed(lean_object* v_a_1776_, lean_object* v_a_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_, lean_object* v_a_1780_, lean_object* v_a_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_){
_start:
{
lean_object* v_res_1788_; 
v_res_1788_ = l_Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers(v_a_1776_, v_a_1777_, v_a_1778_, v_a_1779_, v_a_1780_, v_a_1781_, v_a_1782_, v_a_1783_, v_a_1784_, v_a_1785_, v_a_1786_);
lean_dec(v_a_1786_);
lean_dec_ref(v_a_1785_);
lean_dec(v_a_1784_);
lean_dec_ref(v_a_1783_);
lean_dec(v_a_1782_);
lean_dec_ref(v_a_1781_);
lean_dec(v_a_1780_);
lean_dec_ref(v_a_1779_);
lean_dec(v_a_1778_);
lean_dec(v_a_1777_);
lean_dec_ref(v_a_1776_);
return v_res_1788_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5(lean_object* v_00_u03b1_1789_, lean_object* v_x_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_){
_start:
{
lean_object* v___x_1803_; 
v___x_1803_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_x_1790_);
return v___x_1803_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1804_, lean_object* v_x_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_){
_start:
{
lean_object* v_res_1818_; 
v_res_1818_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5(v_00_u03b1_1804_, v_x_1805_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_, v___y_1816_);
lean_dec(v___y_1816_);
lean_dec_ref(v___y_1815_);
lean_dec(v___y_1814_);
lean_dec_ref(v___y_1813_);
lean_dec(v___y_1812_);
lean_dec_ref(v___y_1811_);
lean_dec(v___y_1810_);
lean_dec_ref(v___y_1809_);
lean_dec(v___y_1808_);
lean_dec(v___y_1807_);
lean_dec_ref(v___y_1806_);
return v_res_1818_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4(lean_object* v_oldTraces_1819_, lean_object* v_data_1820_, lean_object* v_ref_1821_, lean_object* v_msg_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_){
_start:
{
lean_object* v___x_1835_; 
v___x_1835_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(v_oldTraces_1819_, v_data_1820_, v_ref_1821_, v_msg_1822_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_);
return v___x_1835_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___boxed(lean_object* v_oldTraces_1836_, lean_object* v_data_1837_, lean_object* v_ref_1838_, lean_object* v_msg_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_){
_start:
{
lean_object* v_res_1852_; 
v_res_1852_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4(v_oldTraces_1836_, v_data_1837_, v_ref_1838_, v_msg_1839_, v___y_1840_, v___y_1841_, v___y_1842_, v___y_1843_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_);
lean_dec(v___y_1850_);
lean_dec_ref(v___y_1849_);
lean_dec(v___y_1848_);
lean_dec_ref(v___y_1847_);
lean_dec(v___y_1846_);
lean_dec_ref(v___y_1845_);
lean_dec(v___y_1844_);
lean_dec_ref(v___y_1843_);
lean_dec(v___y_1842_);
lean_dec(v___y_1841_);
lean_dec_ref(v___y_1840_);
return v_res_1852_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1854_; lean_object* v___x_1855_; 
v___x_1854_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__0));
v___x_1855_ = l_Lean_stringToMessageData(v___x_1854_);
return v___x_1855_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0(lean_object* v_name_1856_, lean_object* v_x_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_){
_start:
{
lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; 
v___x_1870_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___closed__1);
v___x_1871_ = l_Lean_MessageData_ofName(v_name_1856_);
v___x_1872_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1872_, 0, v___x_1870_);
lean_ctor_set(v___x_1872_, 1, v___x_1871_);
v___x_1873_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1873_, 0, v___x_1872_);
return v___x_1873_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed(lean_object* v_name_1874_, lean_object* v_x_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_){
_start:
{
lean_object* v_res_1888_; 
v_res_1888_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0(v_name_1874_, v_x_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_, v___y_1881_, v___y_1882_, v___y_1883_, v___y_1884_, v___y_1885_, v___y_1886_);
lean_dec(v___y_1886_);
lean_dec_ref(v___y_1885_);
lean_dec(v___y_1884_);
lean_dec_ref(v___y_1883_);
lean_dec(v___y_1882_);
lean_dec_ref(v___y_1881_);
lean_dec(v___y_1880_);
lean_dec_ref(v___y_1879_);
lean_dec(v___y_1878_);
lean_dec(v___y_1877_);
lean_dec_ref(v___y_1876_);
lean_dec_ref(v_x_1875_);
return v_res_1888_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0(lean_object* v_e_1889_){
_start:
{
if (lean_ptr_tag(v_e_1889_) == 0)
{
uint8_t v___x_1890_; 
v___x_1890_ = 2;
return v___x_1890_;
}
else
{
lean_object* v_a_1891_; uint8_t v___x_1892_; 
v_a_1891_ = lean_ctor_get(v_e_1889_, 0);
v___x_1892_ = lean_unbox(v_a_1891_);
if (v___x_1892_ == 0)
{
uint8_t v___x_1893_; 
v___x_1893_ = 1;
return v___x_1893_;
}
else
{
uint8_t v___x_1894_; 
v___x_1894_ = 0;
return v___x_1894_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0___boxed(lean_object* v_e_1895_){
_start:
{
uint8_t v_res_1896_; lean_object* v_r_1897_; 
v_res_1896_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0(v_e_1895_);
lean_dec_ref(v_e_1895_);
v_r_1897_ = lean_box(v_res_1896_);
return v_r_1897_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(lean_object* v_cls_1898_, uint8_t v_collapsed_1899_, lean_object* v_tag_1900_, lean_object* v_opts_1901_, uint8_t v_clsEnabled_1902_, lean_object* v_oldTraces_1903_, lean_object* v_msg_1904_, lean_object* v_resStartStop_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_){
_start:
{
lean_object* v_fst_1918_; lean_object* v_snd_1919_; lean_object* v___y_1921_; lean_object* v___y_1922_; lean_object* v_data_1923_; lean_object* v_fst_1934_; lean_object* v_snd_1935_; lean_object* v___x_1936_; uint8_t v___x_1937_; lean_object* v___y_1939_; lean_object* v_a_1940_; uint8_t v___y_1955_; double v___y_1987_; 
v_fst_1918_ = lean_ctor_get(v_resStartStop_1905_, 0);
lean_inc(v_fst_1918_);
v_snd_1919_ = lean_ctor_get(v_resStartStop_1905_, 1);
lean_inc(v_snd_1919_);
lean_dec_ref(v_resStartStop_1905_);
v_fst_1934_ = lean_ctor_get(v_snd_1919_, 0);
lean_inc(v_fst_1934_);
v_snd_1935_ = lean_ctor_get(v_snd_1919_, 1);
lean_inc(v_snd_1935_);
lean_dec(v_snd_1919_);
v___x_1936_ = l_Lean_trace_profiler;
v___x_1937_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1901_, v___x_1936_);
if (v___x_1937_ == 0)
{
v___y_1955_ = v___x_1937_;
goto v___jp_1954_;
}
else
{
lean_object* v___x_1992_; uint8_t v___x_1993_; 
v___x_1992_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1993_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_opts_1901_, v___x_1992_);
if (v___x_1993_ == 0)
{
lean_object* v___x_1994_; lean_object* v___x_1995_; double v___x_1996_; double v___x_1997_; double v___x_1998_; 
v___x_1994_ = l_Lean_trace_profiler_threshold;
v___x_1995_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1901_, v___x_1994_);
v___x_1996_ = lean_float_of_nat(v___x_1995_);
lean_dec(v___x_1995_);
v___x_1997_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1998_ = lean_float_div(v___x_1996_, v___x_1997_);
v___y_1987_ = v___x_1998_;
goto v___jp_1986_;
}
else
{
lean_object* v___x_1999_; lean_object* v___x_2000_; double v___x_2001_; 
v___x_1999_ = l_Lean_trace_profiler_threshold;
v___x_2000_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__7(v_opts_1901_, v___x_1999_);
v___x_2001_ = lean_float_of_nat(v___x_2000_);
lean_dec(v___x_2000_);
v___y_1987_ = v___x_2001_;
goto v___jp_1986_;
}
}
v___jp_1920_:
{
lean_object* v___x_1924_; 
lean_inc(v___y_1921_);
v___x_1924_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__4___redArg(v_oldTraces_1903_, v_data_1923_, v___y_1921_, v___y_1922_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_);
if (lean_ptr_tag(v___x_1924_) == 0)
{
lean_object* v___x_1925_; 
lean_dec_ref_known(v___x_1924_, 1);
v___x_1925_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_fst_1918_);
return v___x_1925_;
}
else
{
lean_object* v_a_1926_; lean_object* v___x_1928_; uint8_t v_isShared_1929_; uint8_t v_isSharedCheck_1933_; 
lean_dec(v_fst_1918_);
v_a_1926_ = lean_ctor_get(v___x_1924_, 0);
v_isSharedCheck_1933_ = !lean_is_exclusive(v___x_1924_);
if (v_isSharedCheck_1933_ == 0)
{
v___x_1928_ = v___x_1924_;
v_isShared_1929_ = v_isSharedCheck_1933_;
goto v_resetjp_1927_;
}
else
{
lean_inc(v_a_1926_);
lean_dec(v___x_1924_);
v___x_1928_ = lean_box(0);
v_isShared_1929_ = v_isSharedCheck_1933_;
goto v_resetjp_1927_;
}
v_resetjp_1927_:
{
lean_object* v___x_1931_; 
if (v_isShared_1929_ == 0)
{
v___x_1931_ = v___x_1928_;
goto v_reusejp_1930_;
}
else
{
lean_object* v_reuseFailAlloc_1932_; 
v_reuseFailAlloc_1932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1932_, 0, v_a_1926_);
v___x_1931_ = v_reuseFailAlloc_1932_;
goto v_reusejp_1930_;
}
v_reusejp_1930_:
{
return v___x_1931_;
}
}
}
}
v___jp_1938_:
{
uint8_t v_result_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; double v___x_1944_; lean_object* v_data_1945_; 
v_result_1941_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0_spec__0(v_fst_1918_);
v___x_1942_ = lean_box(v_result_1941_);
v___x_1943_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1943_, 0, v___x_1942_);
v___x_1944_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1900_);
lean_inc_ref(v___x_1943_);
lean_inc(v_cls_1898_);
v_data_1945_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1945_, 0, v_cls_1898_);
lean_ctor_set(v_data_1945_, 1, v___x_1943_);
lean_ctor_set(v_data_1945_, 2, v_tag_1900_);
lean_ctor_set_float(v_data_1945_, sizeof(void*)*3, v___x_1944_);
lean_ctor_set_float(v_data_1945_, sizeof(void*)*3 + 8, v___x_1944_);
lean_ctor_set_uint8(v_data_1945_, sizeof(void*)*3 + 16, v_collapsed_1899_);
if (v___x_1937_ == 0)
{
lean_dec_ref_known(v___x_1943_, 1);
lean_dec(v_snd_1935_);
lean_dec(v_fst_1934_);
lean_dec_ref(v_tag_1900_);
lean_dec(v_cls_1898_);
v___y_1921_ = v___y_1939_;
v___y_1922_ = v_a_1940_;
v_data_1923_ = v_data_1945_;
goto v___jp_1920_;
}
else
{
lean_object* v_data_1946_; double v___x_1947_; double v___x_1948_; 
lean_dec_ref_known(v_data_1945_, 3);
v_data_1946_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1946_, 0, v_cls_1898_);
lean_ctor_set(v_data_1946_, 1, v___x_1943_);
lean_ctor_set(v_data_1946_, 2, v_tag_1900_);
v___x_1947_ = lean_unbox_float(v_fst_1934_);
lean_dec(v_fst_1934_);
lean_ctor_set_float(v_data_1946_, sizeof(void*)*3, v___x_1947_);
v___x_1948_ = lean_unbox_float(v_snd_1935_);
lean_dec(v_snd_1935_);
lean_ctor_set_float(v_data_1946_, sizeof(void*)*3 + 8, v___x_1948_);
lean_ctor_set_uint8(v_data_1946_, sizeof(void*)*3 + 16, v_collapsed_1899_);
v___y_1921_ = v___y_1939_;
v___y_1922_ = v_a_1940_;
v_data_1923_ = v_data_1946_;
goto v___jp_1920_;
}
}
v___jp_1949_:
{
lean_object* v_ref_1950_; lean_object* v___x_1951_; 
v_ref_1950_ = lean_ctor_get(v___y_1915_, 2);
lean_inc(v___y_1916_);
lean_inc_ref(v___y_1915_);
lean_inc(v___y_1914_);
lean_inc_ref(v___y_1913_);
lean_inc(v___y_1912_);
lean_inc_ref(v___y_1911_);
lean_inc(v___y_1910_);
lean_inc_ref(v___y_1909_);
lean_inc(v___y_1908_);
lean_inc(v___y_1907_);
lean_inc_ref(v___y_1906_);
lean_inc(v_fst_1918_);
v___x_1951_ = lean_apply_13(v_msg_1904_, v_fst_1918_, v___y_1906_, v___y_1907_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, lean_box(0));
if (lean_ptr_tag(v___x_1951_) == 0)
{
lean_object* v_a_1952_; 
v_a_1952_ = lean_ctor_get(v___x_1951_, 0);
lean_inc(v_a_1952_);
lean_dec_ref_known(v___x_1951_, 1);
v___y_1939_ = v_ref_1950_;
v_a_1940_ = v_a_1952_;
goto v___jp_1938_;
}
else
{
lean_object* v___x_1953_; 
lean_dec_ref_known(v___x_1951_, 1);
v___x_1953_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3___closed__1);
v___y_1939_ = v_ref_1950_;
v_a_1940_ = v___x_1953_;
goto v___jp_1938_;
}
}
v___jp_1954_:
{
if (v_clsEnabled_1902_ == 0)
{
if (v___y_1955_ == 0)
{
lean_object* v___x_1956_; lean_object* v_traceState_1957_; lean_object* v_env_1958_; lean_object* v_nextMacroScope_1959_; lean_object* v_ngen_1960_; lean_object* v_auxDeclNGen_1961_; lean_object* v_cache_1962_; lean_object* v_recordedDeps_1963_; lean_object* v_messages_1964_; lean_object* v_infoState_1965_; lean_object* v_snapshotTasks_1966_; lean_object* v___x_1968_; uint8_t v_isShared_1969_; uint8_t v_isSharedCheck_1985_; 
lean_dec(v_snd_1935_);
lean_dec(v_fst_1934_);
lean_dec_ref(v_msg_1904_);
lean_dec_ref(v_tag_1900_);
lean_dec(v_cls_1898_);
v___x_1956_ = lean_st_ref_take(v___y_1916_);
v_traceState_1957_ = lean_ctor_get(v___x_1956_, 4);
v_env_1958_ = lean_ctor_get(v___x_1956_, 0);
v_nextMacroScope_1959_ = lean_ctor_get(v___x_1956_, 1);
v_ngen_1960_ = lean_ctor_get(v___x_1956_, 2);
v_auxDeclNGen_1961_ = lean_ctor_get(v___x_1956_, 3);
v_cache_1962_ = lean_ctor_get(v___x_1956_, 5);
v_recordedDeps_1963_ = lean_ctor_get(v___x_1956_, 6);
v_messages_1964_ = lean_ctor_get(v___x_1956_, 7);
v_infoState_1965_ = lean_ctor_get(v___x_1956_, 8);
v_snapshotTasks_1966_ = lean_ctor_get(v___x_1956_, 9);
v_isSharedCheck_1985_ = !lean_is_exclusive(v___x_1956_);
if (v_isSharedCheck_1985_ == 0)
{
v___x_1968_ = v___x_1956_;
v_isShared_1969_ = v_isSharedCheck_1985_;
goto v_resetjp_1967_;
}
else
{
lean_inc(v_snapshotTasks_1966_);
lean_inc(v_infoState_1965_);
lean_inc(v_messages_1964_);
lean_inc(v_recordedDeps_1963_);
lean_inc(v_cache_1962_);
lean_inc(v_traceState_1957_);
lean_inc(v_auxDeclNGen_1961_);
lean_inc(v_ngen_1960_);
lean_inc(v_nextMacroScope_1959_);
lean_inc(v_env_1958_);
lean_dec(v___x_1956_);
v___x_1968_ = lean_box(0);
v_isShared_1969_ = v_isSharedCheck_1985_;
goto v_resetjp_1967_;
}
v_resetjp_1967_:
{
uint64_t v_tid_1970_; lean_object* v_traces_1971_; lean_object* v___x_1973_; uint8_t v_isShared_1974_; uint8_t v_isSharedCheck_1984_; 
v_tid_1970_ = lean_ctor_get_uint64(v_traceState_1957_, sizeof(void*)*1);
v_traces_1971_ = lean_ctor_get(v_traceState_1957_, 0);
v_isSharedCheck_1984_ = !lean_is_exclusive(v_traceState_1957_);
if (v_isSharedCheck_1984_ == 0)
{
v___x_1973_ = v_traceState_1957_;
v_isShared_1974_ = v_isSharedCheck_1984_;
goto v_resetjp_1972_;
}
else
{
lean_inc(v_traces_1971_);
lean_dec(v_traceState_1957_);
v___x_1973_ = lean_box(0);
v_isShared_1974_ = v_isSharedCheck_1984_;
goto v_resetjp_1972_;
}
v_resetjp_1972_:
{
lean_object* v___x_1975_; lean_object* v___x_1977_; 
v___x_1975_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1903_, v_traces_1971_);
lean_dec_ref(v_traces_1971_);
if (v_isShared_1974_ == 0)
{
lean_ctor_set(v___x_1973_, 0, v___x_1975_);
v___x_1977_ = v___x_1973_;
goto v_reusejp_1976_;
}
else
{
lean_object* v_reuseFailAlloc_1983_; 
v_reuseFailAlloc_1983_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1983_, 0, v___x_1975_);
lean_ctor_set_uint64(v_reuseFailAlloc_1983_, sizeof(void*)*1, v_tid_1970_);
v___x_1977_ = v_reuseFailAlloc_1983_;
goto v_reusejp_1976_;
}
v_reusejp_1976_:
{
lean_object* v___x_1979_; 
if (v_isShared_1969_ == 0)
{
lean_ctor_set(v___x_1968_, 4, v___x_1977_);
v___x_1979_ = v___x_1968_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1982_; 
v_reuseFailAlloc_1982_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1982_, 0, v_env_1958_);
lean_ctor_set(v_reuseFailAlloc_1982_, 1, v_nextMacroScope_1959_);
lean_ctor_set(v_reuseFailAlloc_1982_, 2, v_ngen_1960_);
lean_ctor_set(v_reuseFailAlloc_1982_, 3, v_auxDeclNGen_1961_);
lean_ctor_set(v_reuseFailAlloc_1982_, 4, v___x_1977_);
lean_ctor_set(v_reuseFailAlloc_1982_, 5, v_cache_1962_);
lean_ctor_set(v_reuseFailAlloc_1982_, 6, v_recordedDeps_1963_);
lean_ctor_set(v_reuseFailAlloc_1982_, 7, v_messages_1964_);
lean_ctor_set(v_reuseFailAlloc_1982_, 8, v_infoState_1965_);
lean_ctor_set(v_reuseFailAlloc_1982_, 9, v_snapshotTasks_1966_);
v___x_1979_ = v_reuseFailAlloc_1982_;
goto v_reusejp_1978_;
}
v_reusejp_1978_:
{
lean_object* v___x_1980_; lean_object* v___x_1981_; 
v___x_1980_ = lean_st_ref_put(v___y_1916_, v___x_1979_);
v___x_1981_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__3_spec__5___redArg(v_fst_1918_);
return v___x_1981_;
}
}
}
}
}
else
{
goto v___jp_1949_;
}
}
else
{
goto v___jp_1949_;
}
}
v___jp_1986_:
{
double v___x_1988_; double v___x_1989_; double v___x_1990_; uint8_t v___x_1991_; 
v___x_1988_ = lean_unbox_float(v_snd_1935_);
v___x_1989_ = lean_unbox_float(v_fst_1934_);
v___x_1990_ = lean_float_sub(v___x_1988_, v___x_1989_);
v___x_1991_ = lean_float_decLt(v___y_1987_, v___x_1990_);
v___y_1955_ = v___x_1991_;
goto v___jp_1954_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0___boxed(lean_object** _args){
lean_object* v_cls_2002_ = _args[0];
lean_object* v_collapsed_2003_ = _args[1];
lean_object* v_tag_2004_ = _args[2];
lean_object* v_opts_2005_ = _args[3];
lean_object* v_clsEnabled_2006_ = _args[4];
lean_object* v_oldTraces_2007_ = _args[5];
lean_object* v_msg_2008_ = _args[6];
lean_object* v_resStartStop_2009_ = _args[7];
lean_object* v___y_2010_ = _args[8];
lean_object* v___y_2011_ = _args[9];
lean_object* v___y_2012_ = _args[10];
lean_object* v___y_2013_ = _args[11];
lean_object* v___y_2014_ = _args[12];
lean_object* v___y_2015_ = _args[13];
lean_object* v___y_2016_ = _args[14];
lean_object* v___y_2017_ = _args[15];
lean_object* v___y_2018_ = _args[16];
lean_object* v___y_2019_ = _args[17];
lean_object* v___y_2020_ = _args[18];
lean_object* v___y_2021_ = _args[19];
_start:
{
uint8_t v_collapsed_boxed_2022_; uint8_t v_clsEnabled_boxed_2023_; lean_object* v_res_2024_; 
v_collapsed_boxed_2022_ = lean_unbox(v_collapsed_2003_);
v_clsEnabled_boxed_2023_ = lean_unbox(v_clsEnabled_2006_);
v_res_2024_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v_cls_2002_, v_collapsed_boxed_2022_, v_tag_2004_, v_opts_2005_, v_clsEnabled_boxed_2023_, v_oldTraces_2007_, v_msg_2008_, v_resStartStop_2009_, v___y_2010_, v___y_2011_, v___y_2012_, v___y_2013_, v___y_2014_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_, v___y_2020_);
lean_dec(v___y_2020_);
lean_dec_ref(v___y_2019_);
lean_dec(v___y_2018_);
lean_dec_ref(v___y_2017_);
lean_dec(v___y_2016_);
lean_dec_ref(v___y_2015_);
lean_dec(v___y_2014_);
lean_dec_ref(v___y_2013_);
lean_dec(v___y_2012_);
lean_dec(v___y_2011_);
lean_dec_ref(v___y_2010_);
lean_dec_ref(v_opts_2005_);
return v_res_2024_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1(void){
_start:
{
lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; 
v___x_2029_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2030_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact___lam__0___closed__10));
v___x_2031_ = l_Lean_Name_append(v___x_2030_, v___x_2029_);
return v___x_2031_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3(void){
_start:
{
lean_object* v___x_2033_; lean_object* v___x_2034_; 
v___x_2033_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__2));
v___x_2034_ = l_Lean_stringToMessageData(v___x_2033_);
return v___x_2034_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline(lean_object* v_a_2035_, lean_object* v_a_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_, lean_object* v_a_2039_, lean_object* v_a_2040_, lean_object* v_a_2041_, lean_object* v_a_2042_, lean_object* v_a_2043_, lean_object* v_a_2044_, lean_object* v_a_2045_){
_start:
{
uint8_t v___y_2048_; uint8_t v___y_2049_; lean_object* v___y_2050_; lean_object* v___y_2066_; uint8_t v___y_2067_; uint8_t v___y_2068_; lean_object* v___y_2069_; lean_object* v___y_2070_; lean_object* v___y_2071_; lean_object* v___y_2072_; uint8_t v___y_2073_; uint8_t v___y_2074_; lean_object* v___y_2075_; lean_object* v___y_2076_; lean_object* v___y_2077_; lean_object* v___y_2078_; lean_object* v___y_2079_; lean_object* v___y_2080_; lean_object* v___y_2081_; lean_object* v___y_2082_; lean_object* v___y_2083_; lean_object* v___y_2084_; lean_object* v___y_2085_; lean_object* v___y_2086_; lean_object* v_a_2087_; lean_object* v___y_2097_; uint8_t v___y_2098_; lean_object* v___y_2099_; uint8_t v___y_2100_; lean_object* v___y_2101_; lean_object* v___y_2102_; lean_object* v___y_2103_; lean_object* v___y_2104_; uint8_t v___y_2105_; uint8_t v___y_2106_; lean_object* v___y_2107_; lean_object* v___y_2108_; lean_object* v___y_2109_; lean_object* v___y_2110_; lean_object* v___y_2111_; lean_object* v___y_2112_; lean_object* v___y_2113_; lean_object* v___y_2114_; lean_object* v___y_2115_; lean_object* v___y_2116_; lean_object* v___y_2117_; lean_object* v_a_2118_; lean_object* v___y_2131_; uint8_t v___y_2132_; uint8_t v___y_2133_; lean_object* v___y_2134_; lean_object* v___y_2135_; lean_object* v___y_2136_; lean_object* v___y_2137_; uint8_t v___y_2138_; lean_object* v___y_2139_; uint8_t v___y_2140_; lean_object* v___y_2141_; lean_object* v___y_2142_; lean_object* v___y_2143_; lean_object* v___y_2144_; lean_object* v___y_2145_; lean_object* v___y_2146_; lean_object* v___y_2147_; lean_object* v___y_2148_; lean_object* v___y_2149_; lean_object* v___y_2150_; lean_object* v___y_2192_; uint8_t v___y_2193_; lean_object* v___y_2194_; lean_object* v___y_2195_; lean_object* v___y_2196_; lean_object* v___y_2197_; lean_object* v___y_2198_; lean_object* v___y_2199_; lean_object* v___y_2200_; lean_object* v___y_2201_; lean_object* v___y_2202_; lean_object* v___y_2203_; lean_object* v___y_2204_; lean_object* v___y_2242_; lean_object* v___y_2243_; lean_object* v___y_2244_; lean_object* v___y_2245_; lean_object* v___y_2246_; lean_object* v___y_2247_; lean_object* v___y_2248_; uint8_t v___y_2249_; lean_object* v___y_2250_; lean_object* v___y_2251_; lean_object* v___y_2252_; lean_object* v___y_2253_; lean_object* v___y_2254_; lean_object* v___y_2255_; lean_object* v___y_2267_; lean_object* v___y_2268_; lean_object* v___y_2269_; lean_object* v___y_2270_; lean_object* v___y_2271_; lean_object* v___y_2272_; lean_object* v___y_2273_; lean_object* v___y_2274_; lean_object* v___y_2275_; lean_object* v___y_2276_; uint8_t v___y_2277_; uint8_t v___y_2278_; lean_object* v___y_2279_; lean_object* v___y_2280_; uint8_t v___y_2281_; lean_object* v___y_2282_; lean_object* v___y_2283_; lean_object* v___y_2284_; lean_object* v___y_2285_; lean_object* v___y_2286_; lean_object* v___y_2287_; lean_object* v_a_2288_; lean_object* v___y_2298_; lean_object* v___y_2299_; lean_object* v___y_2300_; lean_object* v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v___y_2304_; lean_object* v___y_2305_; lean_object* v___y_2306_; uint8_t v___y_2307_; uint8_t v___y_2308_; lean_object* v___y_2309_; lean_object* v___y_2310_; uint8_t v___y_2311_; lean_object* v___y_2312_; lean_object* v___y_2313_; lean_object* v___y_2314_; lean_object* v___y_2315_; lean_object* v___y_2316_; lean_object* v___y_2317_; lean_object* v___y_2318_; lean_object* v_a_2319_; lean_object* v___y_2332_; lean_object* v___y_2333_; lean_object* v___y_2334_; lean_object* v___y_2335_; lean_object* v___y_2336_; lean_object* v___y_2337_; lean_object* v___y_2338_; lean_object* v___y_2339_; uint8_t v___y_2340_; lean_object* v___y_2341_; uint8_t v___y_2342_; lean_object* v___y_2343_; lean_object* v___y_2344_; uint8_t v___y_2345_; lean_object* v___y_2346_; lean_object* v___y_2347_; lean_object* v___y_2348_; lean_object* v___y_2349_; lean_object* v___y_2350_; lean_object* v___y_2351_; uint8_t v___y_2393_; lean_object* v___y_2394_; uint8_t v_fixedInt_2395_; lean_object* v___y_2396_; lean_object* v___y_2397_; lean_object* v___y_2398_; lean_object* v___y_2399_; lean_object* v___y_2400_; lean_object* v___y_2401_; lean_object* v___y_2402_; lean_object* v___y_2403_; lean_object* v___y_2404_; lean_object* v___y_2405_; lean_object* v___y_2406_; lean_object* v___y_2425_; lean_object* v___y_2426_; lean_object* v___y_2427_; lean_object* v___y_2428_; lean_object* v___y_2429_; lean_object* v___y_2430_; lean_object* v___y_2431_; uint8_t v___y_2432_; lean_object* v___y_2433_; lean_object* v___y_2434_; lean_object* v___y_2435_; lean_object* v___y_2436_; lean_object* v___y_2437_; lean_object* v___y_2438_; lean_object* v___y_2451_; lean_object* v___y_2452_; lean_object* v___y_2453_; lean_object* v___y_2454_; lean_object* v___y_2455_; lean_object* v___y_2456_; lean_object* v___y_2457_; lean_object* v___y_2458_; lean_object* v___y_2459_; lean_object* v___y_2460_; uint8_t v___y_2461_; lean_object* v___y_2462_; uint8_t v___y_2463_; lean_object* v___y_2464_; uint8_t v___y_2465_; lean_object* v___y_2466_; lean_object* v___y_2467_; lean_object* v___y_2468_; lean_object* v___y_2469_; lean_object* v___y_2470_; lean_object* v___y_2471_; lean_object* v_a_2472_; lean_object* v___y_2482_; lean_object* v___y_2483_; lean_object* v___y_2484_; lean_object* v___y_2485_; lean_object* v___y_2486_; lean_object* v___y_2487_; lean_object* v___y_2488_; lean_object* v___y_2489_; lean_object* v___y_2490_; lean_object* v___y_2491_; uint8_t v___y_2492_; lean_object* v___y_2493_; uint8_t v___y_2494_; lean_object* v___y_2495_; lean_object* v___y_2496_; uint8_t v___y_2497_; lean_object* v___y_2498_; lean_object* v___y_2499_; lean_object* v___y_2500_; lean_object* v___y_2501_; lean_object* v___y_2502_; lean_object* v_a_2503_; lean_object* v___y_2516_; lean_object* v___y_2517_; lean_object* v___y_2518_; lean_object* v___y_2519_; lean_object* v___y_2520_; lean_object* v___y_2521_; lean_object* v___y_2522_; lean_object* v___y_2523_; lean_object* v___y_2524_; uint8_t v___y_2525_; lean_object* v___y_2526_; uint8_t v___y_2527_; lean_object* v___y_2528_; lean_object* v___y_2529_; uint8_t v___y_2530_; lean_object* v___y_2531_; lean_object* v___y_2532_; lean_object* v___y_2533_; lean_object* v___y_2534_; lean_object* v___y_2535_; lean_object* v___y_2577_; uint8_t v_fixedInt_2578_; uint8_t v_enums_2579_; uint8_t v___y_2580_; lean_object* v___y_2581_; lean_object* v___y_2582_; lean_object* v___y_2583_; lean_object* v___y_2584_; lean_object* v___y_2585_; lean_object* v___y_2586_; lean_object* v___y_2587_; lean_object* v___y_2588_; lean_object* v___y_2589_; lean_object* v___y_2590_; lean_object* v___y_2591_; lean_object* v___y_2610_; lean_object* v___y_2611_; lean_object* v___y_2612_; lean_object* v___y_2613_; lean_object* v___y_2614_; lean_object* v___y_2615_; lean_object* v___y_2616_; uint8_t v___y_2617_; lean_object* v___y_2618_; lean_object* v___y_2619_; lean_object* v___y_2620_; lean_object* v___y_2621_; lean_object* v___y_2622_; lean_object* v___y_2623_; lean_object* v___y_2637_; lean_object* v___y_2638_; lean_object* v___y_2639_; lean_object* v___y_2640_; lean_object* v___y_2641_; lean_object* v___y_2642_; lean_object* v___y_2643_; lean_object* v___y_2644_; uint8_t v___y_2645_; lean_object* v___y_2646_; lean_object* v___y_2647_; uint8_t v___y_2648_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v___y_2651_; uint8_t v___y_2652_; lean_object* v___y_2653_; lean_object* v___y_2654_; lean_object* v___y_2655_; lean_object* v___y_2656_; lean_object* v___y_2657_; lean_object* v_a_2658_; lean_object* v___y_2668_; lean_object* v___y_2669_; lean_object* v___y_2670_; lean_object* v___y_2671_; lean_object* v___y_2672_; lean_object* v___y_2673_; lean_object* v___y_2674_; uint8_t v___y_2675_; lean_object* v___y_2676_; lean_object* v___y_2677_; uint8_t v___y_2678_; lean_object* v___y_2679_; lean_object* v___y_2680_; lean_object* v___y_2681_; lean_object* v___y_2682_; uint8_t v___y_2683_; lean_object* v___y_2684_; lean_object* v___y_2685_; lean_object* v___y_2686_; lean_object* v___y_2687_; lean_object* v___y_2688_; lean_object* v_a_2689_; lean_object* v___y_2702_; lean_object* v___y_2703_; lean_object* v___y_2704_; lean_object* v___y_2705_; lean_object* v___y_2706_; lean_object* v___y_2707_; lean_object* v___y_2708_; uint8_t v___y_2709_; lean_object* v___y_2710_; lean_object* v___y_2711_; uint8_t v___y_2712_; lean_object* v___y_2713_; uint8_t v___y_2714_; lean_object* v___y_2715_; lean_object* v___y_2716_; lean_object* v___y_2717_; lean_object* v___y_2718_; lean_object* v___y_2719_; lean_object* v___y_2720_; lean_object* v___y_2721_; uint8_t v___y_2763_; lean_object* v___y_2764_; uint8_t v_structures_2765_; uint8_t v_fixedInt_2766_; uint8_t v_enums_2767_; lean_object* v___y_2768_; lean_object* v___y_2769_; lean_object* v___y_2770_; lean_object* v___y_2771_; lean_object* v___y_2772_; lean_object* v___y_2773_; lean_object* v___y_2774_; lean_object* v___y_2775_; lean_object* v___y_2776_; lean_object* v___y_2777_; lean_object* v___y_2778_; lean_object* v___y_2797_; lean_object* v___y_2798_; lean_object* v___y_2799_; lean_object* v___y_2800_; lean_object* v___y_2801_; lean_object* v___y_2802_; uint8_t v___y_2803_; lean_object* v___y_2804_; lean_object* v___y_2805_; lean_object* v___y_2806_; lean_object* v___y_2807_; lean_object* v___y_2808_; lean_object* v___y_2809_; lean_object* v___y_2810_; lean_object* v___y_2825_; lean_object* v___y_2826_; lean_object* v___y_2827_; lean_object* v___y_2828_; lean_object* v___y_2829_; lean_object* v___y_2830_; lean_object* v___y_2831_; lean_object* v___y_2832_; lean_object* v___y_2833_; lean_object* v___y_2834_; uint8_t v___y_2835_; lean_object* v___y_2836_; lean_object* v___y_2837_; uint8_t v___y_2838_; lean_object* v___y_2839_; lean_object* v___y_2840_; lean_object* v___y_2841_; lean_object* v___y_2842_; lean_object* v___y_2843_; lean_object* v___y_2844_; uint8_t v___y_2845_; lean_object* v_a_2846_; lean_object* v___y_2859_; lean_object* v___y_2860_; lean_object* v___y_2861_; lean_object* v___y_2862_; lean_object* v___y_2863_; lean_object* v___y_2864_; lean_object* v___y_2865_; lean_object* v___y_2866_; lean_object* v___y_2867_; lean_object* v___y_2868_; lean_object* v___y_2869_; uint8_t v___y_2870_; lean_object* v___y_2871_; lean_object* v___y_2872_; uint8_t v___y_2873_; lean_object* v___y_2874_; lean_object* v___y_2875_; lean_object* v___y_2876_; lean_object* v___y_2877_; lean_object* v___y_2878_; uint8_t v___y_2879_; lean_object* v_a_2880_; lean_object* v___y_2890_; lean_object* v___y_2891_; lean_object* v___y_2892_; lean_object* v___y_2893_; lean_object* v___y_2894_; lean_object* v___y_2895_; lean_object* v___y_2896_; lean_object* v___y_2897_; lean_object* v___y_2898_; lean_object* v___y_2899_; lean_object* v___y_2900_; uint8_t v___y_2901_; lean_object* v___y_2902_; lean_object* v___y_2903_; uint8_t v___y_2904_; lean_object* v___y_2905_; lean_object* v___y_2906_; lean_object* v___y_2907_; lean_object* v___y_2908_; uint8_t v___y_2909_; lean_object* v___y_2951_; lean_object* v___y_2952_; lean_object* v___y_2953_; lean_object* v___y_2954_; lean_object* v___y_2955_; lean_object* v___y_2956_; lean_object* v___y_2957_; lean_object* v___y_2958_; lean_object* v___y_2959_; lean_object* v___y_2960_; lean_object* v___y_2961_; lean_object* v___y_2962_; lean_object* v___y_2963_; lean_object* v___y_2997_; uint8_t v___y_2998_; lean_object* v___y_2999_; lean_object* v___y_3000_; lean_object* v___y_3001_; lean_object* v___y_3002_; lean_object* v___y_3003_; lean_object* v___y_3004_; uint8_t v___y_3005_; lean_object* v___y_3006_; lean_object* v___y_3007_; lean_object* v___y_3008_; lean_object* v___y_3009_; lean_object* v___y_3010_; lean_object* v___y_3011_; lean_object* v___y_3012_; lean_object* v___y_3013_; lean_object* v___y_3014_; lean_object* v___y_3015_; lean_object* v___y_3016_; lean_object* v_a_3017_; lean_object* v___y_3027_; uint8_t v___y_3028_; lean_object* v___y_3029_; lean_object* v___y_3030_; lean_object* v___y_3031_; lean_object* v___y_3032_; lean_object* v___y_3033_; uint8_t v___y_3034_; lean_object* v___y_3035_; lean_object* v___y_3036_; lean_object* v___y_3037_; lean_object* v___y_3038_; lean_object* v___y_3039_; lean_object* v___y_3040_; lean_object* v___y_3041_; lean_object* v___y_3042_; lean_object* v___y_3043_; lean_object* v___y_3044_; lean_object* v___y_3045_; lean_object* v___y_3046_; lean_object* v_a_3047_; lean_object* v___y_3060_; uint8_t v___y_3061_; lean_object* v___y_3062_; lean_object* v___y_3063_; lean_object* v___y_3064_; lean_object* v___y_3065_; lean_object* v___y_3066_; lean_object* v___y_3067_; uint8_t v___y_3068_; lean_object* v___y_3069_; lean_object* v___y_3070_; lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v___y_3073_; lean_object* v___y_3074_; lean_object* v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3077_; lean_object* v___y_3078_; lean_object* v___y_3120_; lean_object* v___y_3121_; lean_object* v___y_3122_; lean_object* v___y_3123_; lean_object* v___y_3124_; lean_object* v___y_3125_; lean_object* v___y_3126_; lean_object* v___y_3127_; lean_object* v___y_3128_; lean_object* v___y_3129_; lean_object* v___y_3130_; lean_object* v___y_3131_; lean_object* v___y_3150_; lean_object* v___y_3151_; lean_object* v___y_3152_; lean_object* v___y_3153_; uint8_t v___y_3154_; lean_object* v___y_3155_; lean_object* v___y_3156_; lean_object* v___y_3157_; lean_object* v___y_3158_; lean_object* v___y_3159_; lean_object* v___y_3160_; lean_object* v___y_3161_; lean_object* v___y_3162_; lean_object* v___y_3163_; lean_object* v___y_3175_; lean_object* v___y_3176_; lean_object* v___y_3177_; uint8_t v___y_3178_; lean_object* v___y_3179_; lean_object* v___y_3180_; uint8_t v___y_3181_; lean_object* v___y_3182_; lean_object* v___y_3183_; lean_object* v___y_3184_; lean_object* v___y_3185_; uint8_t v___y_3186_; lean_object* v___y_3187_; lean_object* v___y_3188_; lean_object* v___y_3189_; lean_object* v___y_3190_; lean_object* v___y_3191_; lean_object* v___y_3192_; lean_object* v___y_3193_; lean_object* v___y_3194_; lean_object* v___y_3195_; lean_object* v_a_3196_; lean_object* v___y_3206_; lean_object* v___y_3207_; lean_object* v___y_3208_; uint8_t v___y_3209_; lean_object* v___y_3210_; lean_object* v___y_3211_; uint8_t v___y_3212_; lean_object* v___y_3213_; lean_object* v___y_3214_; lean_object* v___y_3215_; lean_object* v___y_3216_; lean_object* v___y_3217_; uint8_t v___y_3218_; lean_object* v___y_3219_; lean_object* v___y_3220_; lean_object* v___y_3221_; lean_object* v___y_3222_; lean_object* v___y_3223_; lean_object* v___y_3224_; lean_object* v___y_3225_; lean_object* v___y_3226_; lean_object* v_a_3227_; lean_object* v___y_3240_; lean_object* v___y_3241_; lean_object* v___y_3242_; uint8_t v___y_3243_; lean_object* v___y_3244_; lean_object* v___y_3245_; uint8_t v___y_3246_; lean_object* v___y_3247_; lean_object* v___y_3248_; lean_object* v___y_3249_; lean_object* v___y_3250_; lean_object* v___y_3251_; uint8_t v___y_3252_; lean_object* v___y_3253_; lean_object* v___y_3254_; lean_object* v___y_3255_; lean_object* v___y_3256_; lean_object* v___y_3257_; lean_object* v___y_3258_; lean_object* v___y_3259_; lean_object* v___y_3301_; lean_object* v___y_3302_; lean_object* v___y_3303_; lean_object* v___y_3304_; lean_object* v___y_3305_; lean_object* v___y_3306_; lean_object* v___y_3307_; lean_object* v___y_3308_; lean_object* v___y_3309_; lean_object* v___y_3310_; lean_object* v___y_3311_; lean_object* v___y_3312_; lean_object* v___y_3331_; lean_object* v___y_3332_; lean_object* v___y_3333_; lean_object* v___y_3334_; lean_object* v___y_3335_; lean_object* v___y_3336_; lean_object* v___y_3337_; lean_object* v___y_3338_; lean_object* v___y_3339_; lean_object* v___y_3340_; lean_object* v___y_3341_; lean_object* v_toCold_3345_; lean_object* v_options_3346_; uint8_t v_hasTrace_3347_; 
v_toCold_3345_ = lean_ctor_get(v_a_2044_, 0);
v_options_3346_ = lean_ctor_get(v_toCold_3345_, 2);
v_hasTrace_3347_ = lean_ctor_get_uint8(v_options_3346_, sizeof(void*)*1);
if (v_hasTrace_3347_ == 0)
{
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
v___y_3341_ = v_a_2045_;
goto v___jp_3330_;
}
else
{
lean_object* v_inheritedTraceOptions_3348_; lean_object* v_cls_3349_; lean_object* v___x_3350_; uint8_t v___x_3351_; 
v_inheritedTraceOptions_3348_ = lean_ctor_get(v_toCold_3345_, 11);
v_cls_3349_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_3350_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_3351_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3348_, v_options_3346_, v___x_3350_);
if (v___x_3351_ == 0)
{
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
v___y_3341_ = v_a_2045_;
goto v___jp_3330_;
}
else
{
lean_object* v___x_3352_; lean_object* v___x_3353_; 
v___x_3352_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__3);
v___x_3353_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg(v_cls_3349_, v___x_3352_, v_a_2042_, v_a_2043_, v_a_2044_, v_a_2045_);
if (lean_ptr_tag(v___x_3353_) == 0)
{
lean_dec_ref_known(v___x_3353_, 1);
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
v___y_3341_ = v_a_2045_;
goto v___jp_3330_;
}
else
{
lean_object* v_a_3354_; lean_object* v___x_3356_; uint8_t v_isShared_3357_; uint8_t v_isSharedCheck_3361_; 
v_a_3354_ = lean_ctor_get(v___x_3353_, 0);
v_isSharedCheck_3361_ = !lean_is_exclusive(v___x_3353_);
if (v_isSharedCheck_3361_ == 0)
{
v___x_3356_ = v___x_3353_;
v_isShared_3357_ = v_isSharedCheck_3361_;
goto v_resetjp_3355_;
}
else
{
lean_inc(v_a_3354_);
lean_dec(v___x_3353_);
v___x_3356_ = lean_box(0);
v_isShared_3357_ = v_isSharedCheck_3361_;
goto v_resetjp_3355_;
}
v_resetjp_3355_:
{
lean_object* v___x_3359_; 
if (v_isShared_3357_ == 0)
{
v___x_3359_ = v___x_3356_;
goto v_reusejp_3358_;
}
else
{
lean_object* v_reuseFailAlloc_3360_; 
v_reuseFailAlloc_3360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3360_, 0, v_a_3354_);
v___x_3359_ = v_reuseFailAlloc_3360_;
goto v_reusejp_3358_;
}
v_reusejp_3358_:
{
return v___x_3359_;
}
}
}
}
}
v___jp_2047_:
{
if (lean_ptr_tag(v___y_2050_) == 0)
{
lean_object* v_a_2051_; lean_object* v___x_2053_; uint8_t v_isShared_2054_; uint8_t v_isSharedCheck_2064_; 
v_a_2051_ = lean_ctor_get(v___y_2050_, 0);
v_isSharedCheck_2064_ = !lean_is_exclusive(v___y_2050_);
if (v_isSharedCheck_2064_ == 0)
{
v___x_2053_ = v___y_2050_;
v_isShared_2054_ = v_isSharedCheck_2064_;
goto v_resetjp_2052_;
}
else
{
lean_inc(v_a_2051_);
lean_dec(v___y_2050_);
v___x_2053_ = lean_box(0);
v_isShared_2054_ = v_isSharedCheck_2064_;
goto v_resetjp_2052_;
}
v_resetjp_2052_:
{
uint8_t v___x_2055_; 
v___x_2055_ = lean_unbox(v_a_2051_);
lean_dec(v_a_2051_);
if (v___x_2055_ == 0)
{
lean_object* v___x_2056_; lean_object* v___x_2058_; 
v___x_2056_ = lean_box(v___y_2049_);
if (v_isShared_2054_ == 0)
{
lean_ctor_set(v___x_2053_, 0, v___x_2056_);
v___x_2058_ = v___x_2053_;
goto v_reusejp_2057_;
}
else
{
lean_object* v_reuseFailAlloc_2059_; 
v_reuseFailAlloc_2059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2059_, 0, v___x_2056_);
v___x_2058_ = v_reuseFailAlloc_2059_;
goto v_reusejp_2057_;
}
v_reusejp_2057_:
{
return v___x_2058_;
}
}
else
{
lean_object* v___x_2060_; lean_object* v___x_2062_; 
v___x_2060_ = lean_box(v___y_2048_);
if (v_isShared_2054_ == 0)
{
lean_ctor_set(v___x_2053_, 0, v___x_2060_);
v___x_2062_ = v___x_2053_;
goto v_reusejp_2061_;
}
else
{
lean_object* v_reuseFailAlloc_2063_; 
v_reuseFailAlloc_2063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2063_, 0, v___x_2060_);
v___x_2062_ = v_reuseFailAlloc_2063_;
goto v_reusejp_2061_;
}
v_reusejp_2061_:
{
return v___x_2062_;
}
}
}
}
else
{
return v___y_2050_;
}
}
v___jp_2065_:
{
lean_object* v___x_2088_; double v___x_2089_; double v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; 
v___x_2088_ = lean_io_get_num_heartbeats();
v___x_2089_ = lean_float_of_nat(v___y_2082_);
lean_dec(v___y_2082_);
v___x_2090_ = lean_float_of_nat(v___x_2088_);
lean_dec(v___x_2088_);
v___x_2091_ = lean_box_float(v___x_2089_);
v___x_2092_ = lean_box_float(v___x_2090_);
v___x_2093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2093_, 0, v___x_2091_);
lean_ctor_set(v___x_2093_, 1, v___x_2092_);
v___x_2094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2094_, 0, v_a_2087_);
lean_ctor_set(v___x_2094_, 1, v___x_2093_);
lean_inc_ref(v___y_2079_);
lean_inc(v___y_2076_);
v___x_2095_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2076_, v___y_2067_, v___y_2079_, v___y_2085_, v___y_2073_, v___y_2081_, v___y_2078_, v___x_2094_, v___y_2083_, v___y_2070_, v___y_2069_, v___y_2071_, v___y_2077_, v___y_2072_, v___y_2066_, v___y_2086_, v___y_2075_, v___y_2084_, v___y_2080_);
v___y_2048_ = v___y_2074_;
v___y_2049_ = v___y_2068_;
v___y_2050_ = v___x_2095_;
goto v___jp_2047_;
}
v___jp_2096_:
{
lean_object* v___x_2119_; double v___x_2120_; double v___x_2121_; double v___x_2122_; double v___x_2123_; double v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; 
v___x_2119_ = lean_io_mono_nanos_now();
v___x_2120_ = lean_float_of_nat(v___y_2099_);
lean_dec(v___y_2099_);
v___x_2121_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2122_ = lean_float_div(v___x_2120_, v___x_2121_);
v___x_2123_ = lean_float_of_nat(v___x_2119_);
lean_dec(v___x_2119_);
v___x_2124_ = lean_float_div(v___x_2123_, v___x_2121_);
v___x_2125_ = lean_box_float(v___x_2122_);
v___x_2126_ = lean_box_float(v___x_2124_);
v___x_2127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2127_, 0, v___x_2125_);
lean_ctor_set(v___x_2127_, 1, v___x_2126_);
v___x_2128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2128_, 0, v_a_2118_);
lean_ctor_set(v___x_2128_, 1, v___x_2127_);
lean_inc_ref(v___y_2111_);
lean_inc(v___y_2108_);
v___x_2129_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2108_, v___y_2098_, v___y_2111_, v___y_2116_, v___y_2105_, v___y_2113_, v___y_2110_, v___x_2128_, v___y_2114_, v___y_2102_, v___y_2101_, v___y_2103_, v___y_2109_, v___y_2104_, v___y_2097_, v___y_2117_, v___y_2107_, v___y_2115_, v___y_2112_);
v___y_2048_ = v___y_2106_;
v___y_2049_ = v___y_2100_;
v___y_2050_ = v___x_2129_;
goto v___jp_2047_;
}
v___jp_2130_:
{
lean_object* v___x_2151_; lean_object* v_a_2152_; lean_object* v___x_2153_; uint8_t v___x_2154_; 
v___x_2151_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2146_);
v_a_2152_ = lean_ctor_get(v___x_2151_, 0);
lean_inc(v_a_2152_);
lean_dec_ref(v___x_2151_);
v___x_2153_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2154_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2149_, v___x_2153_);
if (v___x_2154_ == 0)
{
lean_object* v___x_2155_; lean_object* v___x_2156_; 
v___x_2155_ = lean_io_mono_nanos_now();
lean_inc(v___y_2146_);
lean_inc_ref(v___y_2148_);
lean_inc(v___y_2141_);
lean_inc_ref(v___y_2150_);
lean_inc(v___y_2131_);
lean_inc_ref(v___y_2137_);
lean_inc(v___y_2143_);
lean_inc_ref(v___y_2136_);
lean_inc(v___y_2134_);
lean_inc(v___y_2135_);
lean_inc_ref(v___y_2147_);
v___x_2156_ = lean_apply_12(v___y_2139_, v___y_2147_, v___y_2135_, v___y_2134_, v___y_2136_, v___y_2143_, v___y_2137_, v___y_2131_, v___y_2150_, v___y_2141_, v___y_2148_, v___y_2146_, lean_box(0));
if (lean_ptr_tag(v___x_2156_) == 0)
{
lean_object* v_a_2157_; lean_object* v___x_2159_; uint8_t v_isShared_2160_; uint8_t v_isSharedCheck_2164_; 
v_a_2157_ = lean_ctor_get(v___x_2156_, 0);
v_isSharedCheck_2164_ = !lean_is_exclusive(v___x_2156_);
if (v_isSharedCheck_2164_ == 0)
{
v___x_2159_ = v___x_2156_;
v_isShared_2160_ = v_isSharedCheck_2164_;
goto v_resetjp_2158_;
}
else
{
lean_inc(v_a_2157_);
lean_dec(v___x_2156_);
v___x_2159_ = lean_box(0);
v_isShared_2160_ = v_isSharedCheck_2164_;
goto v_resetjp_2158_;
}
v_resetjp_2158_:
{
lean_object* v___x_2162_; 
if (v_isShared_2160_ == 0)
{
lean_ctor_set_tag(v___x_2159_, 1);
v___x_2162_ = v___x_2159_;
goto v_reusejp_2161_;
}
else
{
lean_object* v_reuseFailAlloc_2163_; 
v_reuseFailAlloc_2163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2163_, 0, v_a_2157_);
v___x_2162_ = v_reuseFailAlloc_2163_;
goto v_reusejp_2161_;
}
v_reusejp_2161_:
{
v___y_2097_ = v___y_2131_;
v___y_2098_ = v___y_2132_;
v___y_2099_ = v___x_2155_;
v___y_2100_ = v___y_2133_;
v___y_2101_ = v___y_2134_;
v___y_2102_ = v___y_2135_;
v___y_2103_ = v___y_2136_;
v___y_2104_ = v___y_2137_;
v___y_2105_ = v___y_2138_;
v___y_2106_ = v___y_2140_;
v___y_2107_ = v___y_2141_;
v___y_2108_ = v___y_2142_;
v___y_2109_ = v___y_2143_;
v___y_2110_ = v___y_2144_;
v___y_2111_ = v___y_2145_;
v___y_2112_ = v___y_2146_;
v___y_2113_ = v_a_2152_;
v___y_2114_ = v___y_2147_;
v___y_2115_ = v___y_2148_;
v___y_2116_ = v___y_2149_;
v___y_2117_ = v___y_2150_;
v_a_2118_ = v___x_2162_;
goto v___jp_2096_;
}
}
}
else
{
lean_object* v_a_2165_; lean_object* v___x_2167_; uint8_t v_isShared_2168_; uint8_t v_isSharedCheck_2172_; 
v_a_2165_ = lean_ctor_get(v___x_2156_, 0);
v_isSharedCheck_2172_ = !lean_is_exclusive(v___x_2156_);
if (v_isSharedCheck_2172_ == 0)
{
v___x_2167_ = v___x_2156_;
v_isShared_2168_ = v_isSharedCheck_2172_;
goto v_resetjp_2166_;
}
else
{
lean_inc(v_a_2165_);
lean_dec(v___x_2156_);
v___x_2167_ = lean_box(0);
v_isShared_2168_ = v_isSharedCheck_2172_;
goto v_resetjp_2166_;
}
v_resetjp_2166_:
{
lean_object* v___x_2170_; 
if (v_isShared_2168_ == 0)
{
lean_ctor_set_tag(v___x_2167_, 0);
v___x_2170_ = v___x_2167_;
goto v_reusejp_2169_;
}
else
{
lean_object* v_reuseFailAlloc_2171_; 
v_reuseFailAlloc_2171_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2171_, 0, v_a_2165_);
v___x_2170_ = v_reuseFailAlloc_2171_;
goto v_reusejp_2169_;
}
v_reusejp_2169_:
{
v___y_2097_ = v___y_2131_;
v___y_2098_ = v___y_2132_;
v___y_2099_ = v___x_2155_;
v___y_2100_ = v___y_2133_;
v___y_2101_ = v___y_2134_;
v___y_2102_ = v___y_2135_;
v___y_2103_ = v___y_2136_;
v___y_2104_ = v___y_2137_;
v___y_2105_ = v___y_2138_;
v___y_2106_ = v___y_2140_;
v___y_2107_ = v___y_2141_;
v___y_2108_ = v___y_2142_;
v___y_2109_ = v___y_2143_;
v___y_2110_ = v___y_2144_;
v___y_2111_ = v___y_2145_;
v___y_2112_ = v___y_2146_;
v___y_2113_ = v_a_2152_;
v___y_2114_ = v___y_2147_;
v___y_2115_ = v___y_2148_;
v___y_2116_ = v___y_2149_;
v___y_2117_ = v___y_2150_;
v_a_2118_ = v___x_2170_;
goto v___jp_2096_;
}
}
}
}
else
{
lean_object* v___x_2173_; lean_object* v___x_2174_; 
v___x_2173_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2146_);
lean_inc_ref(v___y_2148_);
lean_inc(v___y_2141_);
lean_inc_ref(v___y_2150_);
lean_inc(v___y_2131_);
lean_inc_ref(v___y_2137_);
lean_inc(v___y_2143_);
lean_inc_ref(v___y_2136_);
lean_inc(v___y_2134_);
lean_inc(v___y_2135_);
lean_inc_ref(v___y_2147_);
v___x_2174_ = lean_apply_12(v___y_2139_, v___y_2147_, v___y_2135_, v___y_2134_, v___y_2136_, v___y_2143_, v___y_2137_, v___y_2131_, v___y_2150_, v___y_2141_, v___y_2148_, v___y_2146_, lean_box(0));
if (lean_ptr_tag(v___x_2174_) == 0)
{
lean_object* v_a_2175_; lean_object* v___x_2177_; uint8_t v_isShared_2178_; uint8_t v_isSharedCheck_2182_; 
v_a_2175_ = lean_ctor_get(v___x_2174_, 0);
v_isSharedCheck_2182_ = !lean_is_exclusive(v___x_2174_);
if (v_isSharedCheck_2182_ == 0)
{
v___x_2177_ = v___x_2174_;
v_isShared_2178_ = v_isSharedCheck_2182_;
goto v_resetjp_2176_;
}
else
{
lean_inc(v_a_2175_);
lean_dec(v___x_2174_);
v___x_2177_ = lean_box(0);
v_isShared_2178_ = v_isSharedCheck_2182_;
goto v_resetjp_2176_;
}
v_resetjp_2176_:
{
lean_object* v___x_2180_; 
if (v_isShared_2178_ == 0)
{
lean_ctor_set_tag(v___x_2177_, 1);
v___x_2180_ = v___x_2177_;
goto v_reusejp_2179_;
}
else
{
lean_object* v_reuseFailAlloc_2181_; 
v_reuseFailAlloc_2181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2181_, 0, v_a_2175_);
v___x_2180_ = v_reuseFailAlloc_2181_;
goto v_reusejp_2179_;
}
v_reusejp_2179_:
{
v___y_2066_ = v___y_2131_;
v___y_2067_ = v___y_2132_;
v___y_2068_ = v___y_2133_;
v___y_2069_ = v___y_2134_;
v___y_2070_ = v___y_2135_;
v___y_2071_ = v___y_2136_;
v___y_2072_ = v___y_2137_;
v___y_2073_ = v___y_2138_;
v___y_2074_ = v___y_2140_;
v___y_2075_ = v___y_2141_;
v___y_2076_ = v___y_2142_;
v___y_2077_ = v___y_2143_;
v___y_2078_ = v___y_2144_;
v___y_2079_ = v___y_2145_;
v___y_2080_ = v___y_2146_;
v___y_2081_ = v_a_2152_;
v___y_2082_ = v___x_2173_;
v___y_2083_ = v___y_2147_;
v___y_2084_ = v___y_2148_;
v___y_2085_ = v___y_2149_;
v___y_2086_ = v___y_2150_;
v_a_2087_ = v___x_2180_;
goto v___jp_2065_;
}
}
}
else
{
lean_object* v_a_2183_; lean_object* v___x_2185_; uint8_t v_isShared_2186_; uint8_t v_isSharedCheck_2190_; 
v_a_2183_ = lean_ctor_get(v___x_2174_, 0);
v_isSharedCheck_2190_ = !lean_is_exclusive(v___x_2174_);
if (v_isSharedCheck_2190_ == 0)
{
v___x_2185_ = v___x_2174_;
v_isShared_2186_ = v_isSharedCheck_2190_;
goto v_resetjp_2184_;
}
else
{
lean_inc(v_a_2183_);
lean_dec(v___x_2174_);
v___x_2185_ = lean_box(0);
v_isShared_2186_ = v_isSharedCheck_2190_;
goto v_resetjp_2184_;
}
v_resetjp_2184_:
{
lean_object* v___x_2188_; 
if (v_isShared_2186_ == 0)
{
lean_ctor_set_tag(v___x_2185_, 0);
v___x_2188_ = v___x_2185_;
goto v_reusejp_2187_;
}
else
{
lean_object* v_reuseFailAlloc_2189_; 
v_reuseFailAlloc_2189_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2189_, 0, v_a_2183_);
v___x_2188_ = v_reuseFailAlloc_2189_;
goto v_reusejp_2187_;
}
v_reusejp_2187_:
{
v___y_2066_ = v___y_2131_;
v___y_2067_ = v___y_2132_;
v___y_2068_ = v___y_2133_;
v___y_2069_ = v___y_2134_;
v___y_2070_ = v___y_2135_;
v___y_2071_ = v___y_2136_;
v___y_2072_ = v___y_2137_;
v___y_2073_ = v___y_2138_;
v___y_2074_ = v___y_2140_;
v___y_2075_ = v___y_2141_;
v___y_2076_ = v___y_2142_;
v___y_2077_ = v___y_2143_;
v___y_2078_ = v___y_2144_;
v___y_2079_ = v___y_2145_;
v___y_2080_ = v___y_2146_;
v___y_2081_ = v_a_2152_;
v___y_2082_ = v___x_2173_;
v___y_2083_ = v___y_2147_;
v___y_2084_ = v___y_2148_;
v___y_2085_ = v___y_2149_;
v___y_2086_ = v___y_2150_;
v_a_2087_ = v___x_2188_;
goto v___jp_2065_;
}
}
}
}
}
v___jp_2191_:
{
lean_object* v___x_2205_; lean_object* v_a_2206_; lean_object* v___x_2207_; 
v___x_2205_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_passPipeline___redArg(v___y_2194_);
v_a_2206_ = lean_ctor_get(v___x_2205_, 0);
lean_inc(v_a_2206_);
lean_dec_ref(v___x_2205_);
v___x_2207_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Pass_fixpointPipeline(v_a_2206_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_);
lean_dec(v_a_2206_);
if (lean_ptr_tag(v___x_2207_) == 0)
{
lean_object* v_a_2208_; uint8_t v___x_2209_; 
v_a_2208_ = lean_ctor_get(v___x_2207_, 0);
v___x_2209_ = lean_unbox(v_a_2208_);
if (v___x_2209_ == 0)
{
uint8_t v_shortCircuit_2210_; 
v_shortCircuit_2210_ = lean_ctor_get_uint8(v___y_2192_, sizeof(void*)*3 + 9);
if (v_shortCircuit_2210_ == 0)
{
return v___x_2207_;
}
else
{
lean_object* v___x_2211_; lean_object* v_toCold_2212_; lean_object* v_options_2213_; uint8_t v_hasTrace_2214_; 
lean_inc(v_a_2208_);
lean_dec_ref_known(v___x_2207_, 1);
v___x_2211_ = l_Lean_Meta_Tactic_BVDecide_Normalize_shortCircuitPass;
v_toCold_2212_ = lean_ctor_get(v___y_2203_, 0);
v_options_2213_ = lean_ctor_get(v_toCold_2212_, 2);
v_hasTrace_2214_ = lean_ctor_get_uint8(v_options_2213_, sizeof(void*)*1);
if (v_hasTrace_2214_ == 0)
{
lean_object* v_run_x27_2215_; lean_object* v___x_2216_; uint8_t v___x_2217_; 
v_run_x27_2215_ = lean_ctor_get(v___x_2211_, 1);
lean_inc_ref(v_run_x27_2215_);
lean_inc(v___y_2204_);
lean_inc_ref(v___y_2203_);
lean_inc(v___y_2202_);
lean_inc_ref(v___y_2201_);
lean_inc(v___y_2200_);
lean_inc_ref(v___y_2199_);
lean_inc(v___y_2198_);
lean_inc_ref(v___y_2197_);
lean_inc(v___y_2196_);
lean_inc(v___y_2195_);
lean_inc_ref(v___y_2194_);
v___x_2216_ = lean_apply_12(v_run_x27_2215_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_, lean_box(0));
v___x_2217_ = lean_unbox(v_a_2208_);
lean_dec(v_a_2208_);
v___y_2048_ = v___y_2193_;
v___y_2049_ = v___x_2217_;
v___y_2050_ = v___x_2216_;
goto v___jp_2047_;
}
else
{
lean_object* v_name_2218_; lean_object* v_run_x27_2219_; lean_object* v_inheritedTraceOptions_2220_; lean_object* v___f_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; uint8_t v___x_2225_; 
v_name_2218_ = lean_ctor_get(v___x_2211_, 0);
v_run_x27_2219_ = lean_ctor_get(v___x_2211_, 1);
v_inheritedTraceOptions_2220_ = lean_ctor_get(v_toCold_2212_, 11);
lean_inc(v_name_2218_);
v___f_2221_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2221_, 0, v_name_2218_);
v___x_2222_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2223_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_2224_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2225_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2220_, v_options_2213_, v___x_2224_);
if (v___x_2225_ == 0)
{
lean_object* v___x_2226_; uint8_t v___x_2227_; 
v___x_2226_ = l_Lean_trace_profiler;
v___x_2227_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2213_, v___x_2226_);
if (v___x_2227_ == 0)
{
lean_object* v___x_2228_; uint8_t v___x_2229_; 
lean_dec_ref(v___f_2221_);
lean_inc_ref(v_run_x27_2219_);
lean_inc(v___y_2204_);
lean_inc_ref(v___y_2203_);
lean_inc(v___y_2202_);
lean_inc_ref(v___y_2201_);
lean_inc(v___y_2200_);
lean_inc_ref(v___y_2199_);
lean_inc(v___y_2198_);
lean_inc_ref(v___y_2197_);
lean_inc(v___y_2196_);
lean_inc(v___y_2195_);
lean_inc_ref(v___y_2194_);
v___x_2228_ = lean_apply_12(v_run_x27_2219_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_, lean_box(0));
v___x_2229_ = lean_unbox(v_a_2208_);
lean_dec(v_a_2208_);
v___y_2048_ = v___y_2193_;
v___y_2049_ = v___x_2229_;
v___y_2050_ = v___x_2228_;
goto v___jp_2047_;
}
else
{
uint8_t v___x_2230_; 
v___x_2230_ = lean_unbox(v_a_2208_);
lean_dec(v_a_2208_);
lean_inc_ref(v_run_x27_2219_);
v___y_2131_ = v___y_2200_;
v___y_2132_ = v_hasTrace_2214_;
v___y_2133_ = v___x_2230_;
v___y_2134_ = v___y_2196_;
v___y_2135_ = v___y_2195_;
v___y_2136_ = v___y_2197_;
v___y_2137_ = v___y_2199_;
v___y_2138_ = v___x_2225_;
v___y_2139_ = v_run_x27_2219_;
v___y_2140_ = v___y_2193_;
v___y_2141_ = v___y_2202_;
v___y_2142_ = v___x_2222_;
v___y_2143_ = v___y_2198_;
v___y_2144_ = v___f_2221_;
v___y_2145_ = v___x_2223_;
v___y_2146_ = v___y_2204_;
v___y_2147_ = v___y_2194_;
v___y_2148_ = v___y_2203_;
v___y_2149_ = v_options_2213_;
v___y_2150_ = v___y_2201_;
goto v___jp_2130_;
}
}
else
{
uint8_t v___x_2231_; 
v___x_2231_ = lean_unbox(v_a_2208_);
lean_dec(v_a_2208_);
lean_inc_ref(v_run_x27_2219_);
v___y_2131_ = v___y_2200_;
v___y_2132_ = v_hasTrace_2214_;
v___y_2133_ = v___x_2231_;
v___y_2134_ = v___y_2196_;
v___y_2135_ = v___y_2195_;
v___y_2136_ = v___y_2197_;
v___y_2137_ = v___y_2199_;
v___y_2138_ = v___x_2225_;
v___y_2139_ = v_run_x27_2219_;
v___y_2140_ = v___y_2193_;
v___y_2141_ = v___y_2202_;
v___y_2142_ = v___x_2222_;
v___y_2143_ = v___y_2198_;
v___y_2144_ = v___f_2221_;
v___y_2145_ = v___x_2223_;
v___y_2146_ = v___y_2204_;
v___y_2147_ = v___y_2194_;
v___y_2148_ = v___y_2203_;
v___y_2149_ = v_options_2213_;
v___y_2150_ = v___y_2201_;
goto v___jp_2130_;
}
}
}
}
else
{
lean_object* v___x_2233_; uint8_t v_isShared_2234_; uint8_t v_isSharedCheck_2239_; 
v_isSharedCheck_2239_ = !lean_is_exclusive(v___x_2207_);
if (v_isSharedCheck_2239_ == 0)
{
lean_object* v_unused_2240_; 
v_unused_2240_ = lean_ctor_get(v___x_2207_, 0);
lean_dec(v_unused_2240_);
v___x_2233_ = v___x_2207_;
v_isShared_2234_ = v_isSharedCheck_2239_;
goto v_resetjp_2232_;
}
else
{
lean_dec(v___x_2207_);
v___x_2233_ = lean_box(0);
v_isShared_2234_ = v_isSharedCheck_2239_;
goto v_resetjp_2232_;
}
v_resetjp_2232_:
{
lean_object* v___x_2235_; lean_object* v___x_2237_; 
v___x_2235_ = lean_box(v___y_2193_);
if (v_isShared_2234_ == 0)
{
lean_ctor_set(v___x_2233_, 0, v___x_2235_);
v___x_2237_ = v___x_2233_;
goto v_reusejp_2236_;
}
else
{
lean_object* v_reuseFailAlloc_2238_; 
v_reuseFailAlloc_2238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2238_, 0, v___x_2235_);
v___x_2237_ = v_reuseFailAlloc_2238_;
goto v_reusejp_2236_;
}
v_reusejp_2236_:
{
return v___x_2237_;
}
}
}
}
else
{
return v___x_2207_;
}
}
v___jp_2241_:
{
if (lean_ptr_tag(v___y_2255_) == 0)
{
lean_object* v_a_2256_; lean_object* v___x_2258_; uint8_t v_isShared_2259_; uint8_t v_isSharedCheck_2265_; 
v_a_2256_ = lean_ctor_get(v___y_2255_, 0);
v_isSharedCheck_2265_ = !lean_is_exclusive(v___y_2255_);
if (v_isSharedCheck_2265_ == 0)
{
v___x_2258_ = v___y_2255_;
v_isShared_2259_ = v_isSharedCheck_2265_;
goto v_resetjp_2257_;
}
else
{
lean_inc(v_a_2256_);
lean_dec(v___y_2255_);
v___x_2258_ = lean_box(0);
v_isShared_2259_ = v_isSharedCheck_2265_;
goto v_resetjp_2257_;
}
v_resetjp_2257_:
{
uint8_t v___x_2260_; 
v___x_2260_ = lean_unbox(v_a_2256_);
lean_dec(v_a_2256_);
if (v___x_2260_ == 0)
{
lean_del_object(v___x_2258_);
v___y_2192_ = v___y_2248_;
v___y_2193_ = v___y_2249_;
v___y_2194_ = v___y_2244_;
v___y_2195_ = v___y_2245_;
v___y_2196_ = v___y_2252_;
v___y_2197_ = v___y_2243_;
v___y_2198_ = v___y_2247_;
v___y_2199_ = v___y_2254_;
v___y_2200_ = v___y_2250_;
v___y_2201_ = v___y_2251_;
v___y_2202_ = v___y_2246_;
v___y_2203_ = v___y_2253_;
v___y_2204_ = v___y_2242_;
goto v___jp_2191_;
}
else
{
lean_object* v___x_2261_; lean_object* v___x_2263_; 
v___x_2261_ = lean_box(v___y_2249_);
if (v_isShared_2259_ == 0)
{
lean_ctor_set(v___x_2258_, 0, v___x_2261_);
v___x_2263_ = v___x_2258_;
goto v_reusejp_2262_;
}
else
{
lean_object* v_reuseFailAlloc_2264_; 
v_reuseFailAlloc_2264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2264_, 0, v___x_2261_);
v___x_2263_ = v_reuseFailAlloc_2264_;
goto v_reusejp_2262_;
}
v_reusejp_2262_:
{
return v___x_2263_;
}
}
}
}
else
{
return v___y_2255_;
}
}
v___jp_2266_:
{
lean_object* v___x_2289_; double v___x_2290_; double v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; 
v___x_2289_ = lean_io_get_num_heartbeats();
v___x_2290_ = lean_float_of_nat(v___y_2273_);
lean_dec(v___y_2273_);
v___x_2291_ = lean_float_of_nat(v___x_2289_);
lean_dec(v___x_2289_);
v___x_2292_ = lean_box_float(v___x_2290_);
v___x_2293_ = lean_box_float(v___x_2291_);
v___x_2294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2294_, 0, v___x_2292_);
lean_ctor_set(v___x_2294_, 1, v___x_2293_);
v___x_2295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2295_, 0, v_a_2288_);
lean_ctor_set(v___x_2295_, 1, v___x_2294_);
lean_inc_ref(v___y_2270_);
lean_inc(v___y_2267_);
v___x_2296_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2267_, v___y_2277_, v___y_2270_, v___y_2286_, v___y_2281_, v___y_2271_, v___y_2287_, v___x_2295_, v___y_2272_, v___y_2275_, v___y_2284_, v___y_2269_, v___y_2276_, v___y_2285_, v___y_2280_, v___y_2282_, v___y_2274_, v___y_2283_, v___y_2268_);
v___y_2242_ = v___y_2268_;
v___y_2243_ = v___y_2269_;
v___y_2244_ = v___y_2272_;
v___y_2245_ = v___y_2275_;
v___y_2246_ = v___y_2274_;
v___y_2247_ = v___y_2276_;
v___y_2248_ = v___y_2279_;
v___y_2249_ = v___y_2278_;
v___y_2250_ = v___y_2280_;
v___y_2251_ = v___y_2282_;
v___y_2252_ = v___y_2284_;
v___y_2253_ = v___y_2283_;
v___y_2254_ = v___y_2285_;
v___y_2255_ = v___x_2296_;
goto v___jp_2241_;
}
v___jp_2297_:
{
lean_object* v___x_2320_; double v___x_2321_; double v___x_2322_; double v___x_2323_; double v___x_2324_; double v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; 
v___x_2320_ = lean_io_mono_nanos_now();
v___x_2321_ = lean_float_of_nat(v___y_2318_);
lean_dec(v___y_2318_);
v___x_2322_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2323_ = lean_float_div(v___x_2321_, v___x_2322_);
v___x_2324_ = lean_float_of_nat(v___x_2320_);
lean_dec(v___x_2320_);
v___x_2325_ = lean_float_div(v___x_2324_, v___x_2322_);
v___x_2326_ = lean_box_float(v___x_2323_);
v___x_2327_ = lean_box_float(v___x_2325_);
v___x_2328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2328_, 0, v___x_2326_);
lean_ctor_set(v___x_2328_, 1, v___x_2327_);
v___x_2329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2329_, 0, v_a_2319_);
lean_ctor_set(v___x_2329_, 1, v___x_2328_);
lean_inc_ref(v___y_2301_);
lean_inc(v___y_2298_);
v___x_2330_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2298_, v___y_2307_, v___y_2301_, v___y_2316_, v___y_2311_, v___y_2302_, v___y_2317_, v___x_2329_, v___y_2303_, v___y_2305_, v___y_2314_, v___y_2300_, v___y_2306_, v___y_2315_, v___y_2310_, v___y_2312_, v___y_2304_, v___y_2313_, v___y_2299_);
v___y_2242_ = v___y_2299_;
v___y_2243_ = v___y_2300_;
v___y_2244_ = v___y_2303_;
v___y_2245_ = v___y_2305_;
v___y_2246_ = v___y_2304_;
v___y_2247_ = v___y_2306_;
v___y_2248_ = v___y_2309_;
v___y_2249_ = v___y_2308_;
v___y_2250_ = v___y_2310_;
v___y_2251_ = v___y_2312_;
v___y_2252_ = v___y_2314_;
v___y_2253_ = v___y_2313_;
v___y_2254_ = v___y_2315_;
v___y_2255_ = v___x_2330_;
goto v___jp_2241_;
}
v___jp_2331_:
{
lean_object* v___x_2352_; lean_object* v_a_2353_; lean_object* v___x_2354_; uint8_t v___x_2355_; 
v___x_2352_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2333_);
v_a_2353_ = lean_ctor_get(v___x_2352_, 0);
lean_inc(v_a_2353_);
lean_dec_ref(v___x_2352_);
v___x_2354_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2355_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2350_, v___x_2354_);
if (v___x_2355_ == 0)
{
lean_object* v___x_2356_; lean_object* v___x_2357_; 
v___x_2356_ = lean_io_mono_nanos_now();
lean_inc(v___y_2333_);
lean_inc_ref(v___y_2348_);
lean_inc(v___y_2337_);
lean_inc_ref(v___y_2346_);
lean_inc(v___y_2344_);
lean_inc_ref(v___y_2349_);
lean_inc(v___y_2339_);
lean_inc_ref(v___y_2334_);
lean_inc(v___y_2347_);
lean_inc(v___y_2338_);
lean_inc_ref(v___y_2336_);
v___x_2357_ = lean_apply_12(v___y_2341_, v___y_2336_, v___y_2338_, v___y_2347_, v___y_2334_, v___y_2339_, v___y_2349_, v___y_2344_, v___y_2346_, v___y_2337_, v___y_2348_, v___y_2333_, lean_box(0));
if (lean_ptr_tag(v___x_2357_) == 0)
{
lean_object* v_a_2358_; lean_object* v___x_2360_; uint8_t v_isShared_2361_; uint8_t v_isSharedCheck_2365_; 
v_a_2358_ = lean_ctor_get(v___x_2357_, 0);
v_isSharedCheck_2365_ = !lean_is_exclusive(v___x_2357_);
if (v_isSharedCheck_2365_ == 0)
{
v___x_2360_ = v___x_2357_;
v_isShared_2361_ = v_isSharedCheck_2365_;
goto v_resetjp_2359_;
}
else
{
lean_inc(v_a_2358_);
lean_dec(v___x_2357_);
v___x_2360_ = lean_box(0);
v_isShared_2361_ = v_isSharedCheck_2365_;
goto v_resetjp_2359_;
}
v_resetjp_2359_:
{
lean_object* v___x_2363_; 
if (v_isShared_2361_ == 0)
{
lean_ctor_set_tag(v___x_2360_, 1);
v___x_2363_ = v___x_2360_;
goto v_reusejp_2362_;
}
else
{
lean_object* v_reuseFailAlloc_2364_; 
v_reuseFailAlloc_2364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2364_, 0, v_a_2358_);
v___x_2363_ = v_reuseFailAlloc_2364_;
goto v_reusejp_2362_;
}
v_reusejp_2362_:
{
v___y_2298_ = v___y_2332_;
v___y_2299_ = v___y_2333_;
v___y_2300_ = v___y_2334_;
v___y_2301_ = v___y_2335_;
v___y_2302_ = v_a_2353_;
v___y_2303_ = v___y_2336_;
v___y_2304_ = v___y_2337_;
v___y_2305_ = v___y_2338_;
v___y_2306_ = v___y_2339_;
v___y_2307_ = v___y_2340_;
v___y_2308_ = v___y_2342_;
v___y_2309_ = v___y_2343_;
v___y_2310_ = v___y_2344_;
v___y_2311_ = v___y_2345_;
v___y_2312_ = v___y_2346_;
v___y_2313_ = v___y_2348_;
v___y_2314_ = v___y_2347_;
v___y_2315_ = v___y_2349_;
v___y_2316_ = v___y_2350_;
v___y_2317_ = v___y_2351_;
v___y_2318_ = v___x_2356_;
v_a_2319_ = v___x_2363_;
goto v___jp_2297_;
}
}
}
else
{
lean_object* v_a_2366_; lean_object* v___x_2368_; uint8_t v_isShared_2369_; uint8_t v_isSharedCheck_2373_; 
v_a_2366_ = lean_ctor_get(v___x_2357_, 0);
v_isSharedCheck_2373_ = !lean_is_exclusive(v___x_2357_);
if (v_isSharedCheck_2373_ == 0)
{
v___x_2368_ = v___x_2357_;
v_isShared_2369_ = v_isSharedCheck_2373_;
goto v_resetjp_2367_;
}
else
{
lean_inc(v_a_2366_);
lean_dec(v___x_2357_);
v___x_2368_ = lean_box(0);
v_isShared_2369_ = v_isSharedCheck_2373_;
goto v_resetjp_2367_;
}
v_resetjp_2367_:
{
lean_object* v___x_2371_; 
if (v_isShared_2369_ == 0)
{
lean_ctor_set_tag(v___x_2368_, 0);
v___x_2371_ = v___x_2368_;
goto v_reusejp_2370_;
}
else
{
lean_object* v_reuseFailAlloc_2372_; 
v_reuseFailAlloc_2372_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2372_, 0, v_a_2366_);
v___x_2371_ = v_reuseFailAlloc_2372_;
goto v_reusejp_2370_;
}
v_reusejp_2370_:
{
v___y_2298_ = v___y_2332_;
v___y_2299_ = v___y_2333_;
v___y_2300_ = v___y_2334_;
v___y_2301_ = v___y_2335_;
v___y_2302_ = v_a_2353_;
v___y_2303_ = v___y_2336_;
v___y_2304_ = v___y_2337_;
v___y_2305_ = v___y_2338_;
v___y_2306_ = v___y_2339_;
v___y_2307_ = v___y_2340_;
v___y_2308_ = v___y_2342_;
v___y_2309_ = v___y_2343_;
v___y_2310_ = v___y_2344_;
v___y_2311_ = v___y_2345_;
v___y_2312_ = v___y_2346_;
v___y_2313_ = v___y_2348_;
v___y_2314_ = v___y_2347_;
v___y_2315_ = v___y_2349_;
v___y_2316_ = v___y_2350_;
v___y_2317_ = v___y_2351_;
v___y_2318_ = v___x_2356_;
v_a_2319_ = v___x_2371_;
goto v___jp_2297_;
}
}
}
}
else
{
lean_object* v___x_2374_; lean_object* v___x_2375_; 
v___x_2374_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2333_);
lean_inc_ref(v___y_2348_);
lean_inc(v___y_2337_);
lean_inc_ref(v___y_2346_);
lean_inc(v___y_2344_);
lean_inc_ref(v___y_2349_);
lean_inc(v___y_2339_);
lean_inc_ref(v___y_2334_);
lean_inc(v___y_2347_);
lean_inc(v___y_2338_);
lean_inc_ref(v___y_2336_);
v___x_2375_ = lean_apply_12(v___y_2341_, v___y_2336_, v___y_2338_, v___y_2347_, v___y_2334_, v___y_2339_, v___y_2349_, v___y_2344_, v___y_2346_, v___y_2337_, v___y_2348_, v___y_2333_, lean_box(0));
if (lean_ptr_tag(v___x_2375_) == 0)
{
lean_object* v_a_2376_; lean_object* v___x_2378_; uint8_t v_isShared_2379_; uint8_t v_isSharedCheck_2383_; 
v_a_2376_ = lean_ctor_get(v___x_2375_, 0);
v_isSharedCheck_2383_ = !lean_is_exclusive(v___x_2375_);
if (v_isSharedCheck_2383_ == 0)
{
v___x_2378_ = v___x_2375_;
v_isShared_2379_ = v_isSharedCheck_2383_;
goto v_resetjp_2377_;
}
else
{
lean_inc(v_a_2376_);
lean_dec(v___x_2375_);
v___x_2378_ = lean_box(0);
v_isShared_2379_ = v_isSharedCheck_2383_;
goto v_resetjp_2377_;
}
v_resetjp_2377_:
{
lean_object* v___x_2381_; 
if (v_isShared_2379_ == 0)
{
lean_ctor_set_tag(v___x_2378_, 1);
v___x_2381_ = v___x_2378_;
goto v_reusejp_2380_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v_a_2376_);
v___x_2381_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2380_;
}
v_reusejp_2380_:
{
v___y_2267_ = v___y_2332_;
v___y_2268_ = v___y_2333_;
v___y_2269_ = v___y_2334_;
v___y_2270_ = v___y_2335_;
v___y_2271_ = v_a_2353_;
v___y_2272_ = v___y_2336_;
v___y_2273_ = v___x_2374_;
v___y_2274_ = v___y_2337_;
v___y_2275_ = v___y_2338_;
v___y_2276_ = v___y_2339_;
v___y_2277_ = v___y_2340_;
v___y_2278_ = v___y_2342_;
v___y_2279_ = v___y_2343_;
v___y_2280_ = v___y_2344_;
v___y_2281_ = v___y_2345_;
v___y_2282_ = v___y_2346_;
v___y_2283_ = v___y_2348_;
v___y_2284_ = v___y_2347_;
v___y_2285_ = v___y_2349_;
v___y_2286_ = v___y_2350_;
v___y_2287_ = v___y_2351_;
v_a_2288_ = v___x_2381_;
goto v___jp_2266_;
}
}
}
else
{
lean_object* v_a_2384_; lean_object* v___x_2386_; uint8_t v_isShared_2387_; uint8_t v_isSharedCheck_2391_; 
v_a_2384_ = lean_ctor_get(v___x_2375_, 0);
v_isSharedCheck_2391_ = !lean_is_exclusive(v___x_2375_);
if (v_isSharedCheck_2391_ == 0)
{
v___x_2386_ = v___x_2375_;
v_isShared_2387_ = v_isSharedCheck_2391_;
goto v_resetjp_2385_;
}
else
{
lean_inc(v_a_2384_);
lean_dec(v___x_2375_);
v___x_2386_ = lean_box(0);
v_isShared_2387_ = v_isSharedCheck_2391_;
goto v_resetjp_2385_;
}
v_resetjp_2385_:
{
lean_object* v___x_2389_; 
if (v_isShared_2387_ == 0)
{
lean_ctor_set_tag(v___x_2386_, 0);
v___x_2389_ = v___x_2386_;
goto v_reusejp_2388_;
}
else
{
lean_object* v_reuseFailAlloc_2390_; 
v_reuseFailAlloc_2390_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2390_, 0, v_a_2384_);
v___x_2389_ = v_reuseFailAlloc_2390_;
goto v_reusejp_2388_;
}
v_reusejp_2388_:
{
v___y_2267_ = v___y_2332_;
v___y_2268_ = v___y_2333_;
v___y_2269_ = v___y_2334_;
v___y_2270_ = v___y_2335_;
v___y_2271_ = v_a_2353_;
v___y_2272_ = v___y_2336_;
v___y_2273_ = v___x_2374_;
v___y_2274_ = v___y_2337_;
v___y_2275_ = v___y_2338_;
v___y_2276_ = v___y_2339_;
v___y_2277_ = v___y_2340_;
v___y_2278_ = v___y_2342_;
v___y_2279_ = v___y_2343_;
v___y_2280_ = v___y_2344_;
v___y_2281_ = v___y_2345_;
v___y_2282_ = v___y_2346_;
v___y_2283_ = v___y_2348_;
v___y_2284_ = v___y_2347_;
v___y_2285_ = v___y_2349_;
v___y_2286_ = v___y_2350_;
v___y_2287_ = v___y_2351_;
v_a_2288_ = v___x_2389_;
goto v___jp_2266_;
}
}
}
}
}
v___jp_2392_:
{
if (v_fixedInt_2395_ == 0)
{
v___y_2192_ = v___y_2394_;
v___y_2193_ = v___y_2393_;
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
v___y_2204_ = v___y_2406_;
goto v___jp_2191_;
}
else
{
lean_object* v___x_2407_; lean_object* v_toCold_2408_; lean_object* v_options_2409_; uint8_t v_hasTrace_2410_; 
v___x_2407_ = l_Lean_Meta_Tactic_BVDecide_Normalize_intToBitVecPass;
v_toCold_2408_ = lean_ctor_get(v___y_2405_, 0);
v_options_2409_ = lean_ctor_get(v_toCold_2408_, 2);
v_hasTrace_2410_ = lean_ctor_get_uint8(v_options_2409_, sizeof(void*)*1);
if (v_hasTrace_2410_ == 0)
{
lean_object* v_run_x27_2411_; lean_object* v___x_2412_; 
v_run_x27_2411_ = lean_ctor_get(v___x_2407_, 1);
lean_inc_ref(v_run_x27_2411_);
lean_inc(v___y_2406_);
lean_inc_ref(v___y_2405_);
lean_inc(v___y_2404_);
lean_inc_ref(v___y_2403_);
lean_inc(v___y_2402_);
lean_inc_ref(v___y_2401_);
lean_inc(v___y_2400_);
lean_inc_ref(v___y_2399_);
lean_inc(v___y_2398_);
lean_inc(v___y_2397_);
lean_inc_ref(v___y_2396_);
v___x_2412_ = lean_apply_12(v_run_x27_2411_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_, v___y_2400_, v___y_2401_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, lean_box(0));
v___y_2242_ = v___y_2406_;
v___y_2243_ = v___y_2399_;
v___y_2244_ = v___y_2396_;
v___y_2245_ = v___y_2397_;
v___y_2246_ = v___y_2404_;
v___y_2247_ = v___y_2400_;
v___y_2248_ = v___y_2394_;
v___y_2249_ = v___y_2393_;
v___y_2250_ = v___y_2402_;
v___y_2251_ = v___y_2403_;
v___y_2252_ = v___y_2398_;
v___y_2253_ = v___y_2405_;
v___y_2254_ = v___y_2401_;
v___y_2255_ = v___x_2412_;
goto v___jp_2241_;
}
else
{
lean_object* v_name_2413_; lean_object* v_run_x27_2414_; lean_object* v_inheritedTraceOptions_2415_; lean_object* v___f_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; uint8_t v___x_2420_; 
v_name_2413_ = lean_ctor_get(v___x_2407_, 0);
v_run_x27_2414_ = lean_ctor_get(v___x_2407_, 1);
v_inheritedTraceOptions_2415_ = lean_ctor_get(v_toCold_2408_, 11);
lean_inc(v_name_2413_);
v___f_2416_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2416_, 0, v_name_2413_);
v___x_2417_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2418_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_2419_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2420_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2415_, v_options_2409_, v___x_2419_);
if (v___x_2420_ == 0)
{
lean_object* v___x_2421_; uint8_t v___x_2422_; 
v___x_2421_ = l_Lean_trace_profiler;
v___x_2422_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2409_, v___x_2421_);
if (v___x_2422_ == 0)
{
lean_object* v___x_2423_; 
lean_dec_ref(v___f_2416_);
lean_inc_ref(v_run_x27_2414_);
lean_inc(v___y_2406_);
lean_inc_ref(v___y_2405_);
lean_inc(v___y_2404_);
lean_inc_ref(v___y_2403_);
lean_inc(v___y_2402_);
lean_inc_ref(v___y_2401_);
lean_inc(v___y_2400_);
lean_inc_ref(v___y_2399_);
lean_inc(v___y_2398_);
lean_inc(v___y_2397_);
lean_inc_ref(v___y_2396_);
v___x_2423_ = lean_apply_12(v_run_x27_2414_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_, v___y_2400_, v___y_2401_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, lean_box(0));
v___y_2242_ = v___y_2406_;
v___y_2243_ = v___y_2399_;
v___y_2244_ = v___y_2396_;
v___y_2245_ = v___y_2397_;
v___y_2246_ = v___y_2404_;
v___y_2247_ = v___y_2400_;
v___y_2248_ = v___y_2394_;
v___y_2249_ = v___y_2393_;
v___y_2250_ = v___y_2402_;
v___y_2251_ = v___y_2403_;
v___y_2252_ = v___y_2398_;
v___y_2253_ = v___y_2405_;
v___y_2254_ = v___y_2401_;
v___y_2255_ = v___x_2423_;
goto v___jp_2241_;
}
else
{
lean_inc_ref(v_run_x27_2414_);
v___y_2332_ = v___x_2417_;
v___y_2333_ = v___y_2406_;
v___y_2334_ = v___y_2399_;
v___y_2335_ = v___x_2418_;
v___y_2336_ = v___y_2396_;
v___y_2337_ = v___y_2404_;
v___y_2338_ = v___y_2397_;
v___y_2339_ = v___y_2400_;
v___y_2340_ = v_hasTrace_2410_;
v___y_2341_ = v_run_x27_2414_;
v___y_2342_ = v___y_2393_;
v___y_2343_ = v___y_2394_;
v___y_2344_ = v___y_2402_;
v___y_2345_ = v___x_2420_;
v___y_2346_ = v___y_2403_;
v___y_2347_ = v___y_2398_;
v___y_2348_ = v___y_2405_;
v___y_2349_ = v___y_2401_;
v___y_2350_ = v_options_2409_;
v___y_2351_ = v___f_2416_;
goto v___jp_2331_;
}
}
else
{
lean_inc_ref(v_run_x27_2414_);
v___y_2332_ = v___x_2417_;
v___y_2333_ = v___y_2406_;
v___y_2334_ = v___y_2399_;
v___y_2335_ = v___x_2418_;
v___y_2336_ = v___y_2396_;
v___y_2337_ = v___y_2404_;
v___y_2338_ = v___y_2397_;
v___y_2339_ = v___y_2400_;
v___y_2340_ = v_hasTrace_2410_;
v___y_2341_ = v_run_x27_2414_;
v___y_2342_ = v___y_2393_;
v___y_2343_ = v___y_2394_;
v___y_2344_ = v___y_2402_;
v___y_2345_ = v___x_2420_;
v___y_2346_ = v___y_2403_;
v___y_2347_ = v___y_2398_;
v___y_2348_ = v___y_2405_;
v___y_2349_ = v___y_2401_;
v___y_2350_ = v_options_2409_;
v___y_2351_ = v___f_2416_;
goto v___jp_2331_;
}
}
}
}
v___jp_2424_:
{
if (lean_ptr_tag(v___y_2438_) == 0)
{
lean_object* v_a_2439_; lean_object* v___x_2441_; uint8_t v_isShared_2442_; uint8_t v_isSharedCheck_2449_; 
v_a_2439_ = lean_ctor_get(v___y_2438_, 0);
v_isSharedCheck_2449_ = !lean_is_exclusive(v___y_2438_);
if (v_isSharedCheck_2449_ == 0)
{
v___x_2441_ = v___y_2438_;
v_isShared_2442_ = v_isSharedCheck_2449_;
goto v_resetjp_2440_;
}
else
{
lean_inc(v_a_2439_);
lean_dec(v___y_2438_);
v___x_2441_ = lean_box(0);
v_isShared_2442_ = v_isSharedCheck_2449_;
goto v_resetjp_2440_;
}
v_resetjp_2440_:
{
uint8_t v___x_2443_; 
v___x_2443_ = lean_unbox(v_a_2439_);
lean_dec(v_a_2439_);
if (v___x_2443_ == 0)
{
uint8_t v_fixedInt_2444_; 
lean_del_object(v___x_2441_);
v_fixedInt_2444_ = lean_ctor_get_uint8(v___y_2433_, sizeof(void*)*3 + 6);
v___y_2393_ = v___y_2432_;
v___y_2394_ = v___y_2433_;
v_fixedInt_2395_ = v_fixedInt_2444_;
v___y_2396_ = v___y_2436_;
v___y_2397_ = v___y_2437_;
v___y_2398_ = v___y_2426_;
v___y_2399_ = v___y_2430_;
v___y_2400_ = v___y_2434_;
v___y_2401_ = v___y_2431_;
v___y_2402_ = v___y_2427_;
v___y_2403_ = v___y_2428_;
v___y_2404_ = v___y_2435_;
v___y_2405_ = v___y_2429_;
v___y_2406_ = v___y_2425_;
goto v___jp_2392_;
}
else
{
lean_object* v___x_2445_; lean_object* v___x_2447_; 
v___x_2445_ = lean_box(v___y_2432_);
if (v_isShared_2442_ == 0)
{
lean_ctor_set(v___x_2441_, 0, v___x_2445_);
v___x_2447_ = v___x_2441_;
goto v_reusejp_2446_;
}
else
{
lean_object* v_reuseFailAlloc_2448_; 
v_reuseFailAlloc_2448_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2448_, 0, v___x_2445_);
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
else
{
return v___y_2438_;
}
}
v___jp_2450_:
{
lean_object* v___x_2473_; double v___x_2474_; double v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; 
v___x_2473_ = lean_io_get_num_heartbeats();
v___x_2474_ = lean_float_of_nat(v___y_2468_);
lean_dec(v___y_2468_);
v___x_2475_ = lean_float_of_nat(v___x_2473_);
lean_dec(v___x_2473_);
v___x_2476_ = lean_box_float(v___x_2474_);
v___x_2477_ = lean_box_float(v___x_2475_);
v___x_2478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2478_, 0, v___x_2476_);
lean_ctor_set(v___x_2478_, 1, v___x_2477_);
v___x_2479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2479_, 0, v_a_2472_);
lean_ctor_set(v___x_2479_, 1, v___x_2478_);
lean_inc_ref(v___y_2471_);
lean_inc(v___y_2460_);
v___x_2480_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2460_, v___y_2465_, v___y_2471_, v___y_2469_, v___y_2461_, v___y_2457_, v___y_2452_, v___x_2479_, v___y_2467_, v___y_2470_, v___y_2453_, v___y_2458_, v___y_2464_, v___y_2459_, v___y_2454_, v___y_2456_, v___y_2466_, v___y_2455_, v___y_2451_);
v___y_2425_ = v___y_2451_;
v___y_2426_ = v___y_2453_;
v___y_2427_ = v___y_2454_;
v___y_2428_ = v___y_2456_;
v___y_2429_ = v___y_2455_;
v___y_2430_ = v___y_2458_;
v___y_2431_ = v___y_2459_;
v___y_2432_ = v___y_2463_;
v___y_2433_ = v___y_2462_;
v___y_2434_ = v___y_2464_;
v___y_2435_ = v___y_2466_;
v___y_2436_ = v___y_2467_;
v___y_2437_ = v___y_2470_;
v___y_2438_ = v___x_2480_;
goto v___jp_2424_;
}
v___jp_2481_:
{
lean_object* v___x_2504_; double v___x_2505_; double v___x_2506_; double v___x_2507_; double v___x_2508_; double v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; 
v___x_2504_ = lean_io_mono_nanos_now();
v___x_2505_ = lean_float_of_nat(v___y_2496_);
lean_dec(v___y_2496_);
v___x_2506_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2507_ = lean_float_div(v___x_2505_, v___x_2506_);
v___x_2508_ = lean_float_of_nat(v___x_2504_);
lean_dec(v___x_2504_);
v___x_2509_ = lean_float_div(v___x_2508_, v___x_2506_);
v___x_2510_ = lean_box_float(v___x_2507_);
v___x_2511_ = lean_box_float(v___x_2509_);
v___x_2512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2512_, 0, v___x_2510_);
lean_ctor_set(v___x_2512_, 1, v___x_2511_);
v___x_2513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2513_, 0, v_a_2503_);
lean_ctor_set(v___x_2513_, 1, v___x_2512_);
lean_inc_ref(v___y_2502_);
lean_inc(v___y_2491_);
v___x_2514_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2491_, v___y_2497_, v___y_2502_, v___y_2500_, v___y_2492_, v___y_2488_, v___y_2483_, v___x_2513_, v___y_2499_, v___y_2501_, v___y_2484_, v___y_2489_, v___y_2495_, v___y_2490_, v___y_2485_, v___y_2487_, v___y_2498_, v___y_2486_, v___y_2482_);
v___y_2425_ = v___y_2482_;
v___y_2426_ = v___y_2484_;
v___y_2427_ = v___y_2485_;
v___y_2428_ = v___y_2487_;
v___y_2429_ = v___y_2486_;
v___y_2430_ = v___y_2489_;
v___y_2431_ = v___y_2490_;
v___y_2432_ = v___y_2494_;
v___y_2433_ = v___y_2493_;
v___y_2434_ = v___y_2495_;
v___y_2435_ = v___y_2498_;
v___y_2436_ = v___y_2499_;
v___y_2437_ = v___y_2501_;
v___y_2438_ = v___x_2514_;
goto v___jp_2424_;
}
v___jp_2515_:
{
lean_object* v___x_2536_; lean_object* v_a_2537_; lean_object* v___x_2538_; uint8_t v___x_2539_; 
v___x_2536_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2516_);
v_a_2537_ = lean_ctor_get(v___x_2536_, 0);
lean_inc(v_a_2537_);
lean_dec_ref(v___x_2536_);
v___x_2538_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2539_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2534_, v___x_2538_);
if (v___x_2539_ == 0)
{
lean_object* v___x_2540_; lean_object* v___x_2541_; 
v___x_2540_ = lean_io_mono_nanos_now();
lean_inc(v___y_2516_);
lean_inc_ref(v___y_2520_);
lean_inc(v___y_2531_);
lean_inc_ref(v___y_2521_);
lean_inc(v___y_2519_);
lean_inc_ref(v___y_2523_);
lean_inc(v___y_2529_);
lean_inc_ref(v___y_2522_);
lean_inc(v___y_2518_);
lean_inc(v___y_2533_);
lean_inc_ref(v___y_2532_);
v___x_2541_ = lean_apply_12(v___y_2526_, v___y_2532_, v___y_2533_, v___y_2518_, v___y_2522_, v___y_2529_, v___y_2523_, v___y_2519_, v___y_2521_, v___y_2531_, v___y_2520_, v___y_2516_, lean_box(0));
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
v___y_2482_ = v___y_2516_;
v___y_2483_ = v___y_2517_;
v___y_2484_ = v___y_2518_;
v___y_2485_ = v___y_2519_;
v___y_2486_ = v___y_2520_;
v___y_2487_ = v___y_2521_;
v___y_2488_ = v_a_2537_;
v___y_2489_ = v___y_2522_;
v___y_2490_ = v___y_2523_;
v___y_2491_ = v___y_2524_;
v___y_2492_ = v___y_2525_;
v___y_2493_ = v___y_2528_;
v___y_2494_ = v___y_2527_;
v___y_2495_ = v___y_2529_;
v___y_2496_ = v___x_2540_;
v___y_2497_ = v___y_2530_;
v___y_2498_ = v___y_2531_;
v___y_2499_ = v___y_2532_;
v___y_2500_ = v___y_2534_;
v___y_2501_ = v___y_2533_;
v___y_2502_ = v___y_2535_;
v_a_2503_ = v___x_2547_;
goto v___jp_2481_;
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
v___y_2482_ = v___y_2516_;
v___y_2483_ = v___y_2517_;
v___y_2484_ = v___y_2518_;
v___y_2485_ = v___y_2519_;
v___y_2486_ = v___y_2520_;
v___y_2487_ = v___y_2521_;
v___y_2488_ = v_a_2537_;
v___y_2489_ = v___y_2522_;
v___y_2490_ = v___y_2523_;
v___y_2491_ = v___y_2524_;
v___y_2492_ = v___y_2525_;
v___y_2493_ = v___y_2528_;
v___y_2494_ = v___y_2527_;
v___y_2495_ = v___y_2529_;
v___y_2496_ = v___x_2540_;
v___y_2497_ = v___y_2530_;
v___y_2498_ = v___y_2531_;
v___y_2499_ = v___y_2532_;
v___y_2500_ = v___y_2534_;
v___y_2501_ = v___y_2533_;
v___y_2502_ = v___y_2535_;
v_a_2503_ = v___x_2555_;
goto v___jp_2481_;
}
}
}
}
else
{
lean_object* v___x_2558_; lean_object* v___x_2559_; 
v___x_2558_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2516_);
lean_inc_ref(v___y_2520_);
lean_inc(v___y_2531_);
lean_inc_ref(v___y_2521_);
lean_inc(v___y_2519_);
lean_inc_ref(v___y_2523_);
lean_inc(v___y_2529_);
lean_inc_ref(v___y_2522_);
lean_inc(v___y_2518_);
lean_inc(v___y_2533_);
lean_inc_ref(v___y_2532_);
v___x_2559_ = lean_apply_12(v___y_2526_, v___y_2532_, v___y_2533_, v___y_2518_, v___y_2522_, v___y_2529_, v___y_2523_, v___y_2519_, v___y_2521_, v___y_2531_, v___y_2520_, v___y_2516_, lean_box(0));
if (lean_ptr_tag(v___x_2559_) == 0)
{
lean_object* v_a_2560_; lean_object* v___x_2562_; uint8_t v_isShared_2563_; uint8_t v_isSharedCheck_2567_; 
v_a_2560_ = lean_ctor_get(v___x_2559_, 0);
v_isSharedCheck_2567_ = !lean_is_exclusive(v___x_2559_);
if (v_isSharedCheck_2567_ == 0)
{
v___x_2562_ = v___x_2559_;
v_isShared_2563_ = v_isSharedCheck_2567_;
goto v_resetjp_2561_;
}
else
{
lean_inc(v_a_2560_);
lean_dec(v___x_2559_);
v___x_2562_ = lean_box(0);
v_isShared_2563_ = v_isSharedCheck_2567_;
goto v_resetjp_2561_;
}
v_resetjp_2561_:
{
lean_object* v___x_2565_; 
if (v_isShared_2563_ == 0)
{
lean_ctor_set_tag(v___x_2562_, 1);
v___x_2565_ = v___x_2562_;
goto v_reusejp_2564_;
}
else
{
lean_object* v_reuseFailAlloc_2566_; 
v_reuseFailAlloc_2566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2566_, 0, v_a_2560_);
v___x_2565_ = v_reuseFailAlloc_2566_;
goto v_reusejp_2564_;
}
v_reusejp_2564_:
{
v___y_2451_ = v___y_2516_;
v___y_2452_ = v___y_2517_;
v___y_2453_ = v___y_2518_;
v___y_2454_ = v___y_2519_;
v___y_2455_ = v___y_2520_;
v___y_2456_ = v___y_2521_;
v___y_2457_ = v_a_2537_;
v___y_2458_ = v___y_2522_;
v___y_2459_ = v___y_2523_;
v___y_2460_ = v___y_2524_;
v___y_2461_ = v___y_2525_;
v___y_2462_ = v___y_2528_;
v___y_2463_ = v___y_2527_;
v___y_2464_ = v___y_2529_;
v___y_2465_ = v___y_2530_;
v___y_2466_ = v___y_2531_;
v___y_2467_ = v___y_2532_;
v___y_2468_ = v___x_2558_;
v___y_2469_ = v___y_2534_;
v___y_2470_ = v___y_2533_;
v___y_2471_ = v___y_2535_;
v_a_2472_ = v___x_2565_;
goto v___jp_2450_;
}
}
}
else
{
lean_object* v_a_2568_; lean_object* v___x_2570_; uint8_t v_isShared_2571_; uint8_t v_isSharedCheck_2575_; 
v_a_2568_ = lean_ctor_get(v___x_2559_, 0);
v_isSharedCheck_2575_ = !lean_is_exclusive(v___x_2559_);
if (v_isSharedCheck_2575_ == 0)
{
v___x_2570_ = v___x_2559_;
v_isShared_2571_ = v_isSharedCheck_2575_;
goto v_resetjp_2569_;
}
else
{
lean_inc(v_a_2568_);
lean_dec(v___x_2559_);
v___x_2570_ = lean_box(0);
v_isShared_2571_ = v_isSharedCheck_2575_;
goto v_resetjp_2569_;
}
v_resetjp_2569_:
{
lean_object* v___x_2573_; 
if (v_isShared_2571_ == 0)
{
lean_ctor_set_tag(v___x_2570_, 0);
v___x_2573_ = v___x_2570_;
goto v_reusejp_2572_;
}
else
{
lean_object* v_reuseFailAlloc_2574_; 
v_reuseFailAlloc_2574_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2574_, 0, v_a_2568_);
v___x_2573_ = v_reuseFailAlloc_2574_;
goto v_reusejp_2572_;
}
v_reusejp_2572_:
{
v___y_2451_ = v___y_2516_;
v___y_2452_ = v___y_2517_;
v___y_2453_ = v___y_2518_;
v___y_2454_ = v___y_2519_;
v___y_2455_ = v___y_2520_;
v___y_2456_ = v___y_2521_;
v___y_2457_ = v_a_2537_;
v___y_2458_ = v___y_2522_;
v___y_2459_ = v___y_2523_;
v___y_2460_ = v___y_2524_;
v___y_2461_ = v___y_2525_;
v___y_2462_ = v___y_2528_;
v___y_2463_ = v___y_2527_;
v___y_2464_ = v___y_2529_;
v___y_2465_ = v___y_2530_;
v___y_2466_ = v___y_2531_;
v___y_2467_ = v___y_2532_;
v___y_2468_ = v___x_2558_;
v___y_2469_ = v___y_2534_;
v___y_2470_ = v___y_2533_;
v___y_2471_ = v___y_2535_;
v_a_2472_ = v___x_2573_;
goto v___jp_2450_;
}
}
}
}
}
v___jp_2576_:
{
if (v_enums_2579_ == 0)
{
v___y_2393_ = v___y_2580_;
v___y_2394_ = v___y_2577_;
v_fixedInt_2395_ = v_fixedInt_2578_;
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
v___y_2406_ = v___y_2591_;
goto v___jp_2392_;
}
else
{
lean_object* v___x_2592_; lean_object* v_toCold_2593_; lean_object* v_options_2594_; uint8_t v_hasTrace_2595_; 
v___x_2592_ = l_Lean_Meta_Tactic_BVDecide_Normalize_enumsPass;
v_toCold_2593_ = lean_ctor_get(v___y_2590_, 0);
v_options_2594_ = lean_ctor_get(v_toCold_2593_, 2);
v_hasTrace_2595_ = lean_ctor_get_uint8(v_options_2594_, sizeof(void*)*1);
if (v_hasTrace_2595_ == 0)
{
lean_object* v_run_x27_2596_; lean_object* v___x_2597_; 
v_run_x27_2596_ = lean_ctor_get(v___x_2592_, 1);
lean_inc_ref(v_run_x27_2596_);
lean_inc(v___y_2591_);
lean_inc_ref(v___y_2590_);
lean_inc(v___y_2589_);
lean_inc_ref(v___y_2588_);
lean_inc(v___y_2587_);
lean_inc_ref(v___y_2586_);
lean_inc(v___y_2585_);
lean_inc_ref(v___y_2584_);
lean_inc(v___y_2583_);
lean_inc(v___y_2582_);
lean_inc_ref(v___y_2581_);
v___x_2597_ = lean_apply_12(v_run_x27_2596_, v___y_2581_, v___y_2582_, v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, lean_box(0));
v___y_2425_ = v___y_2591_;
v___y_2426_ = v___y_2583_;
v___y_2427_ = v___y_2587_;
v___y_2428_ = v___y_2588_;
v___y_2429_ = v___y_2590_;
v___y_2430_ = v___y_2584_;
v___y_2431_ = v___y_2586_;
v___y_2432_ = v___y_2580_;
v___y_2433_ = v___y_2577_;
v___y_2434_ = v___y_2585_;
v___y_2435_ = v___y_2589_;
v___y_2436_ = v___y_2581_;
v___y_2437_ = v___y_2582_;
v___y_2438_ = v___x_2597_;
goto v___jp_2424_;
}
else
{
lean_object* v_name_2598_; lean_object* v_run_x27_2599_; lean_object* v_inheritedTraceOptions_2600_; lean_object* v___f_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; uint8_t v___x_2605_; 
v_name_2598_ = lean_ctor_get(v___x_2592_, 0);
v_run_x27_2599_ = lean_ctor_get(v___x_2592_, 1);
v_inheritedTraceOptions_2600_ = lean_ctor_get(v_toCold_2593_, 11);
lean_inc(v_name_2598_);
v___f_2601_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2601_, 0, v_name_2598_);
v___x_2602_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2603_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_2604_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2605_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2600_, v_options_2594_, v___x_2604_);
if (v___x_2605_ == 0)
{
lean_object* v___x_2606_; uint8_t v___x_2607_; 
v___x_2606_ = l_Lean_trace_profiler;
v___x_2607_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2594_, v___x_2606_);
if (v___x_2607_ == 0)
{
lean_object* v___x_2608_; 
lean_dec_ref(v___f_2601_);
lean_inc_ref(v_run_x27_2599_);
lean_inc(v___y_2591_);
lean_inc_ref(v___y_2590_);
lean_inc(v___y_2589_);
lean_inc_ref(v___y_2588_);
lean_inc(v___y_2587_);
lean_inc_ref(v___y_2586_);
lean_inc(v___y_2585_);
lean_inc_ref(v___y_2584_);
lean_inc(v___y_2583_);
lean_inc(v___y_2582_);
lean_inc_ref(v___y_2581_);
v___x_2608_ = lean_apply_12(v_run_x27_2599_, v___y_2581_, v___y_2582_, v___y_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, lean_box(0));
v___y_2425_ = v___y_2591_;
v___y_2426_ = v___y_2583_;
v___y_2427_ = v___y_2587_;
v___y_2428_ = v___y_2588_;
v___y_2429_ = v___y_2590_;
v___y_2430_ = v___y_2584_;
v___y_2431_ = v___y_2586_;
v___y_2432_ = v___y_2580_;
v___y_2433_ = v___y_2577_;
v___y_2434_ = v___y_2585_;
v___y_2435_ = v___y_2589_;
v___y_2436_ = v___y_2581_;
v___y_2437_ = v___y_2582_;
v___y_2438_ = v___x_2608_;
goto v___jp_2424_;
}
else
{
lean_inc_ref(v_run_x27_2599_);
v___y_2516_ = v___y_2591_;
v___y_2517_ = v___f_2601_;
v___y_2518_ = v___y_2583_;
v___y_2519_ = v___y_2587_;
v___y_2520_ = v___y_2590_;
v___y_2521_ = v___y_2588_;
v___y_2522_ = v___y_2584_;
v___y_2523_ = v___y_2586_;
v___y_2524_ = v___x_2602_;
v___y_2525_ = v___x_2605_;
v___y_2526_ = v_run_x27_2599_;
v___y_2527_ = v___y_2580_;
v___y_2528_ = v___y_2577_;
v___y_2529_ = v___y_2585_;
v___y_2530_ = v_hasTrace_2595_;
v___y_2531_ = v___y_2589_;
v___y_2532_ = v___y_2581_;
v___y_2533_ = v___y_2582_;
v___y_2534_ = v_options_2594_;
v___y_2535_ = v___x_2603_;
goto v___jp_2515_;
}
}
else
{
lean_inc_ref(v_run_x27_2599_);
v___y_2516_ = v___y_2591_;
v___y_2517_ = v___f_2601_;
v___y_2518_ = v___y_2583_;
v___y_2519_ = v___y_2587_;
v___y_2520_ = v___y_2590_;
v___y_2521_ = v___y_2588_;
v___y_2522_ = v___y_2584_;
v___y_2523_ = v___y_2586_;
v___y_2524_ = v___x_2602_;
v___y_2525_ = v___x_2605_;
v___y_2526_ = v_run_x27_2599_;
v___y_2527_ = v___y_2580_;
v___y_2528_ = v___y_2577_;
v___y_2529_ = v___y_2585_;
v___y_2530_ = v_hasTrace_2595_;
v___y_2531_ = v___y_2589_;
v___y_2532_ = v___y_2581_;
v___y_2533_ = v___y_2582_;
v___y_2534_ = v_options_2594_;
v___y_2535_ = v___x_2603_;
goto v___jp_2515_;
}
}
}
}
v___jp_2609_:
{
if (lean_ptr_tag(v___y_2623_) == 0)
{
lean_object* v_a_2624_; lean_object* v___x_2626_; uint8_t v_isShared_2627_; uint8_t v_isSharedCheck_2635_; 
v_a_2624_ = lean_ctor_get(v___y_2623_, 0);
v_isSharedCheck_2635_ = !lean_is_exclusive(v___y_2623_);
if (v_isSharedCheck_2635_ == 0)
{
v___x_2626_ = v___y_2623_;
v_isShared_2627_ = v_isSharedCheck_2635_;
goto v_resetjp_2625_;
}
else
{
lean_inc(v_a_2624_);
lean_dec(v___y_2623_);
v___x_2626_ = lean_box(0);
v_isShared_2627_ = v_isSharedCheck_2635_;
goto v_resetjp_2625_;
}
v_resetjp_2625_:
{
uint8_t v___x_2628_; 
v___x_2628_ = lean_unbox(v_a_2624_);
lean_dec(v_a_2624_);
if (v___x_2628_ == 0)
{
uint8_t v_fixedInt_2629_; uint8_t v_enums_2630_; 
lean_del_object(v___x_2626_);
v_fixedInt_2629_ = lean_ctor_get_uint8(v___y_2616_, sizeof(void*)*3 + 6);
v_enums_2630_ = lean_ctor_get_uint8(v___y_2616_, sizeof(void*)*3 + 7);
v___y_2577_ = v___y_2616_;
v_fixedInt_2578_ = v_fixedInt_2629_;
v_enums_2579_ = v_enums_2630_;
v___y_2580_ = v___y_2617_;
v___y_2581_ = v___y_2612_;
v___y_2582_ = v___y_2611_;
v___y_2583_ = v___y_2614_;
v___y_2584_ = v___y_2615_;
v___y_2585_ = v___y_2613_;
v___y_2586_ = v___y_2621_;
v___y_2587_ = v___y_2622_;
v___y_2588_ = v___y_2618_;
v___y_2589_ = v___y_2610_;
v___y_2590_ = v___y_2620_;
v___y_2591_ = v___y_2619_;
goto v___jp_2576_;
}
else
{
lean_object* v___x_2631_; lean_object* v___x_2633_; 
v___x_2631_ = lean_box(v___y_2617_);
if (v_isShared_2627_ == 0)
{
lean_ctor_set(v___x_2626_, 0, v___x_2631_);
v___x_2633_ = v___x_2626_;
goto v_reusejp_2632_;
}
else
{
lean_object* v_reuseFailAlloc_2634_; 
v_reuseFailAlloc_2634_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2634_, 0, v___x_2631_);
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
else
{
return v___y_2623_;
}
}
v___jp_2636_:
{
lean_object* v___x_2659_; double v___x_2660_; double v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; 
v___x_2659_ = lean_io_get_num_heartbeats();
v___x_2660_ = lean_float_of_nat(v___y_2639_);
lean_dec(v___y_2639_);
v___x_2661_ = lean_float_of_nat(v___x_2659_);
lean_dec(v___x_2659_);
v___x_2662_ = lean_box_float(v___x_2660_);
v___x_2663_ = lean_box_float(v___x_2661_);
v___x_2664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2664_, 0, v___x_2662_);
lean_ctor_set(v___x_2664_, 1, v___x_2663_);
v___x_2665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2665_, 0, v_a_2658_);
lean_ctor_set(v___x_2665_, 1, v___x_2664_);
lean_inc_ref(v___y_2656_);
lean_inc(v___y_2655_);
v___x_2666_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2655_, v___y_2652_, v___y_2656_, v___y_2653_, v___y_2648_, v___y_2649_, v___y_2638_, v___x_2665_, v___y_2641_, v___y_2640_, v___y_2643_, v___y_2644_, v___y_2642_, v___y_2654_, v___y_2657_, v___y_2647_, v___y_2637_, v___y_2651_, v___y_2650_);
v___y_2610_ = v___y_2637_;
v___y_2611_ = v___y_2640_;
v___y_2612_ = v___y_2641_;
v___y_2613_ = v___y_2642_;
v___y_2614_ = v___y_2643_;
v___y_2615_ = v___y_2644_;
v___y_2616_ = v___y_2646_;
v___y_2617_ = v___y_2645_;
v___y_2618_ = v___y_2647_;
v___y_2619_ = v___y_2650_;
v___y_2620_ = v___y_2651_;
v___y_2621_ = v___y_2654_;
v___y_2622_ = v___y_2657_;
v___y_2623_ = v___x_2666_;
goto v___jp_2609_;
}
v___jp_2667_:
{
lean_object* v___x_2690_; double v___x_2691_; double v___x_2692_; double v___x_2693_; double v___x_2694_; double v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; 
v___x_2690_ = lean_io_mono_nanos_now();
v___x_2691_ = lean_float_of_nat(v___y_2681_);
lean_dec(v___y_2681_);
v___x_2692_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2693_ = lean_float_div(v___x_2691_, v___x_2692_);
v___x_2694_ = lean_float_of_nat(v___x_2690_);
lean_dec(v___x_2690_);
v___x_2695_ = lean_float_div(v___x_2694_, v___x_2692_);
v___x_2696_ = lean_box_float(v___x_2693_);
v___x_2697_ = lean_box_float(v___x_2695_);
v___x_2698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2698_, 0, v___x_2696_);
lean_ctor_set(v___x_2698_, 1, v___x_2697_);
v___x_2699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2699_, 0, v_a_2689_);
lean_ctor_set(v___x_2699_, 1, v___x_2698_);
lean_inc_ref(v___y_2687_);
lean_inc(v___y_2686_);
v___x_2700_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2686_, v___y_2683_, v___y_2687_, v___y_2684_, v___y_2678_, v___y_2679_, v___y_2669_, v___x_2699_, v___y_2671_, v___y_2670_, v___y_2673_, v___y_2674_, v___y_2672_, v___y_2685_, v___y_2688_, v___y_2677_, v___y_2668_, v___y_2682_, v___y_2680_);
v___y_2610_ = v___y_2668_;
v___y_2611_ = v___y_2670_;
v___y_2612_ = v___y_2671_;
v___y_2613_ = v___y_2672_;
v___y_2614_ = v___y_2673_;
v___y_2615_ = v___y_2674_;
v___y_2616_ = v___y_2676_;
v___y_2617_ = v___y_2675_;
v___y_2618_ = v___y_2677_;
v___y_2619_ = v___y_2680_;
v___y_2620_ = v___y_2682_;
v___y_2621_ = v___y_2685_;
v___y_2622_ = v___y_2688_;
v___y_2623_ = v___x_2700_;
goto v___jp_2609_;
}
v___jp_2701_:
{
lean_object* v___x_2722_; lean_object* v_a_2723_; lean_object* v___x_2724_; uint8_t v___x_2725_; 
v___x_2722_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2713_);
v_a_2723_ = lean_ctor_get(v___x_2722_, 0);
lean_inc(v_a_2723_);
lean_dec_ref(v___x_2722_);
v___x_2724_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2725_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2716_, v___x_2724_);
if (v___x_2725_ == 0)
{
lean_object* v___x_2726_; lean_object* v___x_2727_; 
v___x_2726_ = lean_io_mono_nanos_now();
lean_inc(v___y_2713_);
lean_inc_ref(v___y_2715_);
lean_inc(v___y_2702_);
lean_inc_ref(v___y_2711_);
lean_inc(v___y_2721_);
lean_inc_ref(v___y_2718_);
lean_inc(v___y_2706_);
lean_inc_ref(v___y_2708_);
lean_inc(v___y_2707_);
lean_inc(v___y_2704_);
lean_inc_ref(v___y_2705_);
v___x_2727_ = lean_apply_12(v___y_2717_, v___y_2705_, v___y_2704_, v___y_2707_, v___y_2708_, v___y_2706_, v___y_2718_, v___y_2721_, v___y_2711_, v___y_2702_, v___y_2715_, v___y_2713_, lean_box(0));
if (lean_ptr_tag(v___x_2727_) == 0)
{
lean_object* v_a_2728_; lean_object* v___x_2730_; uint8_t v_isShared_2731_; uint8_t v_isSharedCheck_2735_; 
v_a_2728_ = lean_ctor_get(v___x_2727_, 0);
v_isSharedCheck_2735_ = !lean_is_exclusive(v___x_2727_);
if (v_isSharedCheck_2735_ == 0)
{
v___x_2730_ = v___x_2727_;
v_isShared_2731_ = v_isSharedCheck_2735_;
goto v_resetjp_2729_;
}
else
{
lean_inc(v_a_2728_);
lean_dec(v___x_2727_);
v___x_2730_ = lean_box(0);
v_isShared_2731_ = v_isSharedCheck_2735_;
goto v_resetjp_2729_;
}
v_resetjp_2729_:
{
lean_object* v___x_2733_; 
if (v_isShared_2731_ == 0)
{
lean_ctor_set_tag(v___x_2730_, 1);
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
v___y_2668_ = v___y_2702_;
v___y_2669_ = v___y_2703_;
v___y_2670_ = v___y_2704_;
v___y_2671_ = v___y_2705_;
v___y_2672_ = v___y_2706_;
v___y_2673_ = v___y_2707_;
v___y_2674_ = v___y_2708_;
v___y_2675_ = v___y_2709_;
v___y_2676_ = v___y_2710_;
v___y_2677_ = v___y_2711_;
v___y_2678_ = v___y_2712_;
v___y_2679_ = v_a_2723_;
v___y_2680_ = v___y_2713_;
v___y_2681_ = v___x_2726_;
v___y_2682_ = v___y_2715_;
v___y_2683_ = v___y_2714_;
v___y_2684_ = v___y_2716_;
v___y_2685_ = v___y_2718_;
v___y_2686_ = v___y_2719_;
v___y_2687_ = v___y_2720_;
v___y_2688_ = v___y_2721_;
v_a_2689_ = v___x_2733_;
goto v___jp_2667_;
}
}
}
else
{
lean_object* v_a_2736_; lean_object* v___x_2738_; uint8_t v_isShared_2739_; uint8_t v_isSharedCheck_2743_; 
v_a_2736_ = lean_ctor_get(v___x_2727_, 0);
v_isSharedCheck_2743_ = !lean_is_exclusive(v___x_2727_);
if (v_isSharedCheck_2743_ == 0)
{
v___x_2738_ = v___x_2727_;
v_isShared_2739_ = v_isSharedCheck_2743_;
goto v_resetjp_2737_;
}
else
{
lean_inc(v_a_2736_);
lean_dec(v___x_2727_);
v___x_2738_ = lean_box(0);
v_isShared_2739_ = v_isSharedCheck_2743_;
goto v_resetjp_2737_;
}
v_resetjp_2737_:
{
lean_object* v___x_2741_; 
if (v_isShared_2739_ == 0)
{
lean_ctor_set_tag(v___x_2738_, 0);
v___x_2741_ = v___x_2738_;
goto v_reusejp_2740_;
}
else
{
lean_object* v_reuseFailAlloc_2742_; 
v_reuseFailAlloc_2742_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2742_, 0, v_a_2736_);
v___x_2741_ = v_reuseFailAlloc_2742_;
goto v_reusejp_2740_;
}
v_reusejp_2740_:
{
v___y_2668_ = v___y_2702_;
v___y_2669_ = v___y_2703_;
v___y_2670_ = v___y_2704_;
v___y_2671_ = v___y_2705_;
v___y_2672_ = v___y_2706_;
v___y_2673_ = v___y_2707_;
v___y_2674_ = v___y_2708_;
v___y_2675_ = v___y_2709_;
v___y_2676_ = v___y_2710_;
v___y_2677_ = v___y_2711_;
v___y_2678_ = v___y_2712_;
v___y_2679_ = v_a_2723_;
v___y_2680_ = v___y_2713_;
v___y_2681_ = v___x_2726_;
v___y_2682_ = v___y_2715_;
v___y_2683_ = v___y_2714_;
v___y_2684_ = v___y_2716_;
v___y_2685_ = v___y_2718_;
v___y_2686_ = v___y_2719_;
v___y_2687_ = v___y_2720_;
v___y_2688_ = v___y_2721_;
v_a_2689_ = v___x_2741_;
goto v___jp_2667_;
}
}
}
}
else
{
lean_object* v___x_2744_; lean_object* v___x_2745_; 
v___x_2744_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2713_);
lean_inc_ref(v___y_2715_);
lean_inc(v___y_2702_);
lean_inc_ref(v___y_2711_);
lean_inc(v___y_2721_);
lean_inc_ref(v___y_2718_);
lean_inc(v___y_2706_);
lean_inc_ref(v___y_2708_);
lean_inc(v___y_2707_);
lean_inc(v___y_2704_);
lean_inc_ref(v___y_2705_);
v___x_2745_ = lean_apply_12(v___y_2717_, v___y_2705_, v___y_2704_, v___y_2707_, v___y_2708_, v___y_2706_, v___y_2718_, v___y_2721_, v___y_2711_, v___y_2702_, v___y_2715_, v___y_2713_, lean_box(0));
if (lean_ptr_tag(v___x_2745_) == 0)
{
lean_object* v_a_2746_; lean_object* v___x_2748_; uint8_t v_isShared_2749_; uint8_t v_isSharedCheck_2753_; 
v_a_2746_ = lean_ctor_get(v___x_2745_, 0);
v_isSharedCheck_2753_ = !lean_is_exclusive(v___x_2745_);
if (v_isSharedCheck_2753_ == 0)
{
v___x_2748_ = v___x_2745_;
v_isShared_2749_ = v_isSharedCheck_2753_;
goto v_resetjp_2747_;
}
else
{
lean_inc(v_a_2746_);
lean_dec(v___x_2745_);
v___x_2748_ = lean_box(0);
v_isShared_2749_ = v_isSharedCheck_2753_;
goto v_resetjp_2747_;
}
v_resetjp_2747_:
{
lean_object* v___x_2751_; 
if (v_isShared_2749_ == 0)
{
lean_ctor_set_tag(v___x_2748_, 1);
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
v___y_2637_ = v___y_2702_;
v___y_2638_ = v___y_2703_;
v___y_2639_ = v___x_2744_;
v___y_2640_ = v___y_2704_;
v___y_2641_ = v___y_2705_;
v___y_2642_ = v___y_2706_;
v___y_2643_ = v___y_2707_;
v___y_2644_ = v___y_2708_;
v___y_2645_ = v___y_2709_;
v___y_2646_ = v___y_2710_;
v___y_2647_ = v___y_2711_;
v___y_2648_ = v___y_2712_;
v___y_2649_ = v_a_2723_;
v___y_2650_ = v___y_2713_;
v___y_2651_ = v___y_2715_;
v___y_2652_ = v___y_2714_;
v___y_2653_ = v___y_2716_;
v___y_2654_ = v___y_2718_;
v___y_2655_ = v___y_2719_;
v___y_2656_ = v___y_2720_;
v___y_2657_ = v___y_2721_;
v_a_2658_ = v___x_2751_;
goto v___jp_2636_;
}
}
}
else
{
lean_object* v_a_2754_; lean_object* v___x_2756_; uint8_t v_isShared_2757_; uint8_t v_isSharedCheck_2761_; 
v_a_2754_ = lean_ctor_get(v___x_2745_, 0);
v_isSharedCheck_2761_ = !lean_is_exclusive(v___x_2745_);
if (v_isSharedCheck_2761_ == 0)
{
v___x_2756_ = v___x_2745_;
v_isShared_2757_ = v_isSharedCheck_2761_;
goto v_resetjp_2755_;
}
else
{
lean_inc(v_a_2754_);
lean_dec(v___x_2745_);
v___x_2756_ = lean_box(0);
v_isShared_2757_ = v_isSharedCheck_2761_;
goto v_resetjp_2755_;
}
v_resetjp_2755_:
{
lean_object* v___x_2759_; 
if (v_isShared_2757_ == 0)
{
lean_ctor_set_tag(v___x_2756_, 0);
v___x_2759_ = v___x_2756_;
goto v_reusejp_2758_;
}
else
{
lean_object* v_reuseFailAlloc_2760_; 
v_reuseFailAlloc_2760_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2760_, 0, v_a_2754_);
v___x_2759_ = v_reuseFailAlloc_2760_;
goto v_reusejp_2758_;
}
v_reusejp_2758_:
{
v___y_2637_ = v___y_2702_;
v___y_2638_ = v___y_2703_;
v___y_2639_ = v___x_2744_;
v___y_2640_ = v___y_2704_;
v___y_2641_ = v___y_2705_;
v___y_2642_ = v___y_2706_;
v___y_2643_ = v___y_2707_;
v___y_2644_ = v___y_2708_;
v___y_2645_ = v___y_2709_;
v___y_2646_ = v___y_2710_;
v___y_2647_ = v___y_2711_;
v___y_2648_ = v___y_2712_;
v___y_2649_ = v_a_2723_;
v___y_2650_ = v___y_2713_;
v___y_2651_ = v___y_2715_;
v___y_2652_ = v___y_2714_;
v___y_2653_ = v___y_2716_;
v___y_2654_ = v___y_2718_;
v___y_2655_ = v___y_2719_;
v___y_2656_ = v___y_2720_;
v___y_2657_ = v___y_2721_;
v_a_2658_ = v___x_2759_;
goto v___jp_2636_;
}
}
}
}
}
v___jp_2762_:
{
if (v_structures_2765_ == 0)
{
v___y_2577_ = v___y_2764_;
v_fixedInt_2578_ = v_fixedInt_2766_;
v_enums_2579_ = v_enums_2767_;
v___y_2580_ = v___y_2763_;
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
v___y_2591_ = v___y_2778_;
goto v___jp_2576_;
}
else
{
lean_object* v___x_2779_; lean_object* v_toCold_2780_; lean_object* v_options_2781_; uint8_t v_hasTrace_2782_; 
v___x_2779_ = l_Lean_Meta_Tactic_BVDecide_Normalize_structuresPass;
v_toCold_2780_ = lean_ctor_get(v___y_2777_, 0);
v_options_2781_ = lean_ctor_get(v_toCold_2780_, 2);
v_hasTrace_2782_ = lean_ctor_get_uint8(v_options_2781_, sizeof(void*)*1);
if (v_hasTrace_2782_ == 0)
{
lean_object* v_run_x27_2783_; lean_object* v___x_2784_; 
v_run_x27_2783_ = lean_ctor_get(v___x_2779_, 1);
lean_inc_ref(v_run_x27_2783_);
lean_inc(v___y_2778_);
lean_inc_ref(v___y_2777_);
lean_inc(v___y_2776_);
lean_inc_ref(v___y_2775_);
lean_inc(v___y_2774_);
lean_inc_ref(v___y_2773_);
lean_inc(v___y_2772_);
lean_inc_ref(v___y_2771_);
lean_inc(v___y_2770_);
lean_inc(v___y_2769_);
lean_inc_ref(v___y_2768_);
v___x_2784_ = lean_apply_12(v_run_x27_2783_, v___y_2768_, v___y_2769_, v___y_2770_, v___y_2771_, v___y_2772_, v___y_2773_, v___y_2774_, v___y_2775_, v___y_2776_, v___y_2777_, v___y_2778_, lean_box(0));
v___y_2610_ = v___y_2776_;
v___y_2611_ = v___y_2769_;
v___y_2612_ = v___y_2768_;
v___y_2613_ = v___y_2772_;
v___y_2614_ = v___y_2770_;
v___y_2615_ = v___y_2771_;
v___y_2616_ = v___y_2764_;
v___y_2617_ = v___y_2763_;
v___y_2618_ = v___y_2775_;
v___y_2619_ = v___y_2778_;
v___y_2620_ = v___y_2777_;
v___y_2621_ = v___y_2773_;
v___y_2622_ = v___y_2774_;
v___y_2623_ = v___x_2784_;
goto v___jp_2609_;
}
else
{
lean_object* v_name_2785_; lean_object* v_run_x27_2786_; lean_object* v_inheritedTraceOptions_2787_; lean_object* v___f_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; uint8_t v___x_2792_; 
v_name_2785_ = lean_ctor_get(v___x_2779_, 0);
v_run_x27_2786_ = lean_ctor_get(v___x_2779_, 1);
v_inheritedTraceOptions_2787_ = lean_ctor_get(v_toCold_2780_, 11);
lean_inc(v_name_2785_);
v___f_2788_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2788_, 0, v_name_2785_);
v___x_2789_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2790_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_2791_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2792_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2787_, v_options_2781_, v___x_2791_);
if (v___x_2792_ == 0)
{
lean_object* v___x_2793_; uint8_t v___x_2794_; 
v___x_2793_ = l_Lean_trace_profiler;
v___x_2794_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2781_, v___x_2793_);
if (v___x_2794_ == 0)
{
lean_object* v___x_2795_; 
lean_dec_ref(v___f_2788_);
lean_inc_ref(v_run_x27_2786_);
lean_inc(v___y_2778_);
lean_inc_ref(v___y_2777_);
lean_inc(v___y_2776_);
lean_inc_ref(v___y_2775_);
lean_inc(v___y_2774_);
lean_inc_ref(v___y_2773_);
lean_inc(v___y_2772_);
lean_inc_ref(v___y_2771_);
lean_inc(v___y_2770_);
lean_inc(v___y_2769_);
lean_inc_ref(v___y_2768_);
v___x_2795_ = lean_apply_12(v_run_x27_2786_, v___y_2768_, v___y_2769_, v___y_2770_, v___y_2771_, v___y_2772_, v___y_2773_, v___y_2774_, v___y_2775_, v___y_2776_, v___y_2777_, v___y_2778_, lean_box(0));
v___y_2610_ = v___y_2776_;
v___y_2611_ = v___y_2769_;
v___y_2612_ = v___y_2768_;
v___y_2613_ = v___y_2772_;
v___y_2614_ = v___y_2770_;
v___y_2615_ = v___y_2771_;
v___y_2616_ = v___y_2764_;
v___y_2617_ = v___y_2763_;
v___y_2618_ = v___y_2775_;
v___y_2619_ = v___y_2778_;
v___y_2620_ = v___y_2777_;
v___y_2621_ = v___y_2773_;
v___y_2622_ = v___y_2774_;
v___y_2623_ = v___x_2795_;
goto v___jp_2609_;
}
else
{
lean_inc_ref(v_run_x27_2786_);
v___y_2702_ = v___y_2776_;
v___y_2703_ = v___f_2788_;
v___y_2704_ = v___y_2769_;
v___y_2705_ = v___y_2768_;
v___y_2706_ = v___y_2772_;
v___y_2707_ = v___y_2770_;
v___y_2708_ = v___y_2771_;
v___y_2709_ = v___y_2763_;
v___y_2710_ = v___y_2764_;
v___y_2711_ = v___y_2775_;
v___y_2712_ = v___x_2792_;
v___y_2713_ = v___y_2778_;
v___y_2714_ = v_hasTrace_2782_;
v___y_2715_ = v___y_2777_;
v___y_2716_ = v_options_2781_;
v___y_2717_ = v_run_x27_2786_;
v___y_2718_ = v___y_2773_;
v___y_2719_ = v___x_2789_;
v___y_2720_ = v___x_2790_;
v___y_2721_ = v___y_2774_;
goto v___jp_2701_;
}
}
else
{
lean_inc_ref(v_run_x27_2786_);
v___y_2702_ = v___y_2776_;
v___y_2703_ = v___f_2788_;
v___y_2704_ = v___y_2769_;
v___y_2705_ = v___y_2768_;
v___y_2706_ = v___y_2772_;
v___y_2707_ = v___y_2770_;
v___y_2708_ = v___y_2771_;
v___y_2709_ = v___y_2763_;
v___y_2710_ = v___y_2764_;
v___y_2711_ = v___y_2775_;
v___y_2712_ = v___x_2792_;
v___y_2713_ = v___y_2778_;
v___y_2714_ = v_hasTrace_2782_;
v___y_2715_ = v___y_2777_;
v___y_2716_ = v_options_2781_;
v___y_2717_ = v_run_x27_2786_;
v___y_2718_ = v___y_2773_;
v___y_2719_ = v___x_2789_;
v___y_2720_ = v___x_2790_;
v___y_2721_ = v___y_2774_;
goto v___jp_2701_;
}
}
}
}
v___jp_2796_:
{
if (lean_ptr_tag(v___y_2810_) == 0)
{
lean_object* v_a_2811_; lean_object* v___x_2813_; uint8_t v_isShared_2814_; uint8_t v_isSharedCheck_2823_; 
v_a_2811_ = lean_ctor_get(v___y_2810_, 0);
v_isSharedCheck_2823_ = !lean_is_exclusive(v___y_2810_);
if (v_isSharedCheck_2823_ == 0)
{
v___x_2813_ = v___y_2810_;
v_isShared_2814_ = v_isSharedCheck_2823_;
goto v_resetjp_2812_;
}
else
{
lean_inc(v_a_2811_);
lean_dec(v___y_2810_);
v___x_2813_ = lean_box(0);
v_isShared_2814_ = v_isSharedCheck_2823_;
goto v_resetjp_2812_;
}
v_resetjp_2812_:
{
uint8_t v___x_2815_; 
v___x_2815_ = lean_unbox(v_a_2811_);
lean_dec(v_a_2811_);
if (v___x_2815_ == 0)
{
uint8_t v_structures_2816_; uint8_t v_fixedInt_2817_; uint8_t v_enums_2818_; 
lean_del_object(v___x_2813_);
v_structures_2816_ = lean_ctor_get_uint8(v___y_2804_, sizeof(void*)*3 + 5);
v_fixedInt_2817_ = lean_ctor_get_uint8(v___y_2804_, sizeof(void*)*3 + 6);
v_enums_2818_ = lean_ctor_get_uint8(v___y_2804_, sizeof(void*)*3 + 7);
v___y_2763_ = v___y_2803_;
v___y_2764_ = v___y_2804_;
v_structures_2765_ = v_structures_2816_;
v_fixedInt_2766_ = v_fixedInt_2817_;
v_enums_2767_ = v_enums_2818_;
v___y_2768_ = v___y_2800_;
v___y_2769_ = v___y_2798_;
v___y_2770_ = v___y_2799_;
v___y_2771_ = v___y_2806_;
v___y_2772_ = v___y_2807_;
v___y_2773_ = v___y_2797_;
v___y_2774_ = v___y_2802_;
v___y_2775_ = v___y_2801_;
v___y_2776_ = v___y_2809_;
v___y_2777_ = v___y_2808_;
v___y_2778_ = v___y_2805_;
goto v___jp_2762_;
}
else
{
lean_object* v___x_2819_; lean_object* v___x_2821_; 
v___x_2819_ = lean_box(v___y_2803_);
if (v_isShared_2814_ == 0)
{
lean_ctor_set(v___x_2813_, 0, v___x_2819_);
v___x_2821_ = v___x_2813_;
goto v_reusejp_2820_;
}
else
{
lean_object* v_reuseFailAlloc_2822_; 
v_reuseFailAlloc_2822_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2822_, 0, v___x_2819_);
v___x_2821_ = v_reuseFailAlloc_2822_;
goto v_reusejp_2820_;
}
v_reusejp_2820_:
{
return v___x_2821_;
}
}
}
}
else
{
return v___y_2810_;
}
}
v___jp_2824_:
{
lean_object* v___x_2847_; double v___x_2848_; double v___x_2849_; double v___x_2850_; double v___x_2851_; double v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; 
v___x_2847_ = lean_io_mono_nanos_now();
v___x_2848_ = lean_float_of_nat(v___y_2844_);
lean_dec(v___y_2844_);
v___x_2849_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2850_ = lean_float_div(v___x_2848_, v___x_2849_);
v___x_2851_ = lean_float_of_nat(v___x_2847_);
lean_dec(v___x_2847_);
v___x_2852_ = lean_float_div(v___x_2851_, v___x_2849_);
v___x_2853_ = lean_box_float(v___x_2850_);
v___x_2854_ = lean_box_float(v___x_2852_);
v___x_2855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2855_, 0, v___x_2853_);
lean_ctor_set(v___x_2855_, 1, v___x_2854_);
v___x_2856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2856_, 0, v_a_2846_);
lean_ctor_set(v___x_2856_, 1, v___x_2855_);
lean_inc_ref(v___y_2832_);
lean_inc(v___y_2825_);
v___x_2857_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2825_, v___y_2838_, v___y_2832_, v___y_2827_, v___y_2845_, v___y_2837_, v___y_2843_, v___x_2856_, v___y_2831_, v___y_2828_, v___y_2829_, v___y_2839_, v___y_2841_, v___y_2826_, v___y_2833_, v___y_2830_, v___y_2842_, v___y_2840_, v___y_2836_);
v___y_2797_ = v___y_2826_;
v___y_2798_ = v___y_2828_;
v___y_2799_ = v___y_2829_;
v___y_2800_ = v___y_2831_;
v___y_2801_ = v___y_2830_;
v___y_2802_ = v___y_2833_;
v___y_2803_ = v___y_2835_;
v___y_2804_ = v___y_2834_;
v___y_2805_ = v___y_2836_;
v___y_2806_ = v___y_2839_;
v___y_2807_ = v___y_2841_;
v___y_2808_ = v___y_2840_;
v___y_2809_ = v___y_2842_;
v___y_2810_ = v___x_2857_;
goto v___jp_2796_;
}
v___jp_2858_:
{
lean_object* v___x_2881_; double v___x_2882_; double v___x_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; 
v___x_2881_ = lean_io_get_num_heartbeats();
v___x_2882_ = lean_float_of_nat(v___y_2860_);
lean_dec(v___y_2860_);
v___x_2883_ = lean_float_of_nat(v___x_2881_);
lean_dec(v___x_2881_);
v___x_2884_ = lean_box_float(v___x_2882_);
v___x_2885_ = lean_box_float(v___x_2883_);
v___x_2886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2886_, 0, v___x_2884_);
lean_ctor_set(v___x_2886_, 1, v___x_2885_);
v___x_2887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2887_, 0, v_a_2880_);
lean_ctor_set(v___x_2887_, 1, v___x_2886_);
lean_inc_ref(v___y_2867_);
lean_inc(v___y_2859_);
v___x_2888_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_2859_, v___y_2873_, v___y_2867_, v___y_2862_, v___y_2879_, v___y_2872_, v___y_2878_, v___x_2887_, v___y_2866_, v___y_2863_, v___y_2864_, v___y_2874_, v___y_2876_, v___y_2861_, v___y_2868_, v___y_2865_, v___y_2877_, v___y_2875_, v___y_2871_);
v___y_2797_ = v___y_2861_;
v___y_2798_ = v___y_2863_;
v___y_2799_ = v___y_2864_;
v___y_2800_ = v___y_2866_;
v___y_2801_ = v___y_2865_;
v___y_2802_ = v___y_2868_;
v___y_2803_ = v___y_2870_;
v___y_2804_ = v___y_2869_;
v___y_2805_ = v___y_2871_;
v___y_2806_ = v___y_2874_;
v___y_2807_ = v___y_2876_;
v___y_2808_ = v___y_2875_;
v___y_2809_ = v___y_2877_;
v___y_2810_ = v___x_2888_;
goto v___jp_2796_;
}
v___jp_2889_:
{
lean_object* v___x_2910_; lean_object* v_a_2911_; lean_object* v___x_2912_; uint8_t v___x_2913_; 
v___x_2910_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_2902_);
v_a_2911_ = lean_ctor_get(v___x_2910_, 0);
lean_inc(v_a_2911_);
lean_dec_ref(v___x_2910_);
v___x_2912_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2913_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_2892_, v___x_2912_);
if (v___x_2913_ == 0)
{
lean_object* v___x_2914_; lean_object* v___x_2915_; 
v___x_2914_ = lean_io_mono_nanos_now();
lean_inc(v___y_2902_);
lean_inc_ref(v___y_2906_);
lean_inc(v___y_2907_);
lean_inc_ref(v___y_2895_);
lean_inc(v___y_2899_);
lean_inc_ref(v___y_2891_);
lean_inc(v___y_2905_);
lean_inc_ref(v___y_2903_);
lean_inc(v___y_2894_);
lean_inc(v___y_2893_);
lean_inc_ref(v___y_2896_);
v___x_2915_ = lean_apply_12(v___y_2897_, v___y_2896_, v___y_2893_, v___y_2894_, v___y_2903_, v___y_2905_, v___y_2891_, v___y_2899_, v___y_2895_, v___y_2907_, v___y_2906_, v___y_2902_, lean_box(0));
if (lean_ptr_tag(v___x_2915_) == 0)
{
lean_object* v_a_2916_; lean_object* v___x_2918_; uint8_t v_isShared_2919_; uint8_t v_isSharedCheck_2923_; 
v_a_2916_ = lean_ctor_get(v___x_2915_, 0);
v_isSharedCheck_2923_ = !lean_is_exclusive(v___x_2915_);
if (v_isSharedCheck_2923_ == 0)
{
v___x_2918_ = v___x_2915_;
v_isShared_2919_ = v_isSharedCheck_2923_;
goto v_resetjp_2917_;
}
else
{
lean_inc(v_a_2916_);
lean_dec(v___x_2915_);
v___x_2918_ = lean_box(0);
v_isShared_2919_ = v_isSharedCheck_2923_;
goto v_resetjp_2917_;
}
v_resetjp_2917_:
{
lean_object* v___x_2921_; 
if (v_isShared_2919_ == 0)
{
lean_ctor_set_tag(v___x_2918_, 1);
v___x_2921_ = v___x_2918_;
goto v_reusejp_2920_;
}
else
{
lean_object* v_reuseFailAlloc_2922_; 
v_reuseFailAlloc_2922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2922_, 0, v_a_2916_);
v___x_2921_ = v_reuseFailAlloc_2922_;
goto v_reusejp_2920_;
}
v_reusejp_2920_:
{
v___y_2825_ = v___y_2890_;
v___y_2826_ = v___y_2891_;
v___y_2827_ = v___y_2892_;
v___y_2828_ = v___y_2893_;
v___y_2829_ = v___y_2894_;
v___y_2830_ = v___y_2895_;
v___y_2831_ = v___y_2896_;
v___y_2832_ = v___y_2898_;
v___y_2833_ = v___y_2899_;
v___y_2834_ = v___y_2900_;
v___y_2835_ = v___y_2901_;
v___y_2836_ = v___y_2902_;
v___y_2837_ = v_a_2911_;
v___y_2838_ = v___y_2904_;
v___y_2839_ = v___y_2903_;
v___y_2840_ = v___y_2906_;
v___y_2841_ = v___y_2905_;
v___y_2842_ = v___y_2907_;
v___y_2843_ = v___y_2908_;
v___y_2844_ = v___x_2914_;
v___y_2845_ = v___y_2909_;
v_a_2846_ = v___x_2921_;
goto v___jp_2824_;
}
}
}
else
{
lean_object* v_a_2924_; lean_object* v___x_2926_; uint8_t v_isShared_2927_; uint8_t v_isSharedCheck_2931_; 
v_a_2924_ = lean_ctor_get(v___x_2915_, 0);
v_isSharedCheck_2931_ = !lean_is_exclusive(v___x_2915_);
if (v_isSharedCheck_2931_ == 0)
{
v___x_2926_ = v___x_2915_;
v_isShared_2927_ = v_isSharedCheck_2931_;
goto v_resetjp_2925_;
}
else
{
lean_inc(v_a_2924_);
lean_dec(v___x_2915_);
v___x_2926_ = lean_box(0);
v_isShared_2927_ = v_isSharedCheck_2931_;
goto v_resetjp_2925_;
}
v_resetjp_2925_:
{
lean_object* v___x_2929_; 
if (v_isShared_2927_ == 0)
{
lean_ctor_set_tag(v___x_2926_, 0);
v___x_2929_ = v___x_2926_;
goto v_reusejp_2928_;
}
else
{
lean_object* v_reuseFailAlloc_2930_; 
v_reuseFailAlloc_2930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2930_, 0, v_a_2924_);
v___x_2929_ = v_reuseFailAlloc_2930_;
goto v_reusejp_2928_;
}
v_reusejp_2928_:
{
v___y_2825_ = v___y_2890_;
v___y_2826_ = v___y_2891_;
v___y_2827_ = v___y_2892_;
v___y_2828_ = v___y_2893_;
v___y_2829_ = v___y_2894_;
v___y_2830_ = v___y_2895_;
v___y_2831_ = v___y_2896_;
v___y_2832_ = v___y_2898_;
v___y_2833_ = v___y_2899_;
v___y_2834_ = v___y_2900_;
v___y_2835_ = v___y_2901_;
v___y_2836_ = v___y_2902_;
v___y_2837_ = v_a_2911_;
v___y_2838_ = v___y_2904_;
v___y_2839_ = v___y_2903_;
v___y_2840_ = v___y_2906_;
v___y_2841_ = v___y_2905_;
v___y_2842_ = v___y_2907_;
v___y_2843_ = v___y_2908_;
v___y_2844_ = v___x_2914_;
v___y_2845_ = v___y_2909_;
v_a_2846_ = v___x_2929_;
goto v___jp_2824_;
}
}
}
}
else
{
lean_object* v___x_2932_; lean_object* v___x_2933_; 
v___x_2932_ = lean_io_get_num_heartbeats();
lean_inc(v___y_2902_);
lean_inc_ref(v___y_2906_);
lean_inc(v___y_2907_);
lean_inc_ref(v___y_2895_);
lean_inc(v___y_2899_);
lean_inc_ref(v___y_2891_);
lean_inc(v___y_2905_);
lean_inc_ref(v___y_2903_);
lean_inc(v___y_2894_);
lean_inc(v___y_2893_);
lean_inc_ref(v___y_2896_);
v___x_2933_ = lean_apply_12(v___y_2897_, v___y_2896_, v___y_2893_, v___y_2894_, v___y_2903_, v___y_2905_, v___y_2891_, v___y_2899_, v___y_2895_, v___y_2907_, v___y_2906_, v___y_2902_, lean_box(0));
if (lean_ptr_tag(v___x_2933_) == 0)
{
lean_object* v_a_2934_; lean_object* v___x_2936_; uint8_t v_isShared_2937_; uint8_t v_isSharedCheck_2941_; 
v_a_2934_ = lean_ctor_get(v___x_2933_, 0);
v_isSharedCheck_2941_ = !lean_is_exclusive(v___x_2933_);
if (v_isSharedCheck_2941_ == 0)
{
v___x_2936_ = v___x_2933_;
v_isShared_2937_ = v_isSharedCheck_2941_;
goto v_resetjp_2935_;
}
else
{
lean_inc(v_a_2934_);
lean_dec(v___x_2933_);
v___x_2936_ = lean_box(0);
v_isShared_2937_ = v_isSharedCheck_2941_;
goto v_resetjp_2935_;
}
v_resetjp_2935_:
{
lean_object* v___x_2939_; 
if (v_isShared_2937_ == 0)
{
lean_ctor_set_tag(v___x_2936_, 1);
v___x_2939_ = v___x_2936_;
goto v_reusejp_2938_;
}
else
{
lean_object* v_reuseFailAlloc_2940_; 
v_reuseFailAlloc_2940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2940_, 0, v_a_2934_);
v___x_2939_ = v_reuseFailAlloc_2940_;
goto v_reusejp_2938_;
}
v_reusejp_2938_:
{
v___y_2859_ = v___y_2890_;
v___y_2860_ = v___x_2932_;
v___y_2861_ = v___y_2891_;
v___y_2862_ = v___y_2892_;
v___y_2863_ = v___y_2893_;
v___y_2864_ = v___y_2894_;
v___y_2865_ = v___y_2895_;
v___y_2866_ = v___y_2896_;
v___y_2867_ = v___y_2898_;
v___y_2868_ = v___y_2899_;
v___y_2869_ = v___y_2900_;
v___y_2870_ = v___y_2901_;
v___y_2871_ = v___y_2902_;
v___y_2872_ = v_a_2911_;
v___y_2873_ = v___y_2904_;
v___y_2874_ = v___y_2903_;
v___y_2875_ = v___y_2906_;
v___y_2876_ = v___y_2905_;
v___y_2877_ = v___y_2907_;
v___y_2878_ = v___y_2908_;
v___y_2879_ = v___y_2909_;
v_a_2880_ = v___x_2939_;
goto v___jp_2858_;
}
}
}
else
{
lean_object* v_a_2942_; lean_object* v___x_2944_; uint8_t v_isShared_2945_; uint8_t v_isSharedCheck_2949_; 
v_a_2942_ = lean_ctor_get(v___x_2933_, 0);
v_isSharedCheck_2949_ = !lean_is_exclusive(v___x_2933_);
if (v_isSharedCheck_2949_ == 0)
{
v___x_2944_ = v___x_2933_;
v_isShared_2945_ = v_isSharedCheck_2949_;
goto v_resetjp_2943_;
}
else
{
lean_inc(v_a_2942_);
lean_dec(v___x_2933_);
v___x_2944_ = lean_box(0);
v_isShared_2945_ = v_isSharedCheck_2949_;
goto v_resetjp_2943_;
}
v_resetjp_2943_:
{
lean_object* v___x_2947_; 
if (v_isShared_2945_ == 0)
{
lean_ctor_set_tag(v___x_2944_, 0);
v___x_2947_ = v___x_2944_;
goto v_reusejp_2946_;
}
else
{
lean_object* v_reuseFailAlloc_2948_; 
v_reuseFailAlloc_2948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2948_, 0, v_a_2942_);
v___x_2947_ = v_reuseFailAlloc_2948_;
goto v_reusejp_2946_;
}
v_reusejp_2946_:
{
v___y_2859_ = v___y_2890_;
v___y_2860_ = v___x_2932_;
v___y_2861_ = v___y_2891_;
v___y_2862_ = v___y_2892_;
v___y_2863_ = v___y_2893_;
v___y_2864_ = v___y_2894_;
v___y_2865_ = v___y_2895_;
v___y_2866_ = v___y_2896_;
v___y_2867_ = v___y_2898_;
v___y_2868_ = v___y_2899_;
v___y_2869_ = v___y_2900_;
v___y_2870_ = v___y_2901_;
v___y_2871_ = v___y_2902_;
v___y_2872_ = v_a_2911_;
v___y_2873_ = v___y_2904_;
v___y_2874_ = v___y_2903_;
v___y_2875_ = v___y_2906_;
v___y_2876_ = v___y_2905_;
v___y_2877_ = v___y_2907_;
v___y_2878_ = v___y_2908_;
v___y_2879_ = v___y_2909_;
v_a_2880_ = v___x_2947_;
goto v___jp_2858_;
}
}
}
}
}
v___jp_2950_:
{
if (lean_ptr_tag(v___y_2963_) == 0)
{
lean_object* v_a_2964_; lean_object* v___x_2966_; uint8_t v_isShared_2967_; uint8_t v_isSharedCheck_2995_; 
v_a_2964_ = lean_ctor_get(v___y_2963_, 0);
v_isSharedCheck_2995_ = !lean_is_exclusive(v___y_2963_);
if (v_isSharedCheck_2995_ == 0)
{
v___x_2966_ = v___y_2963_;
v_isShared_2967_ = v_isSharedCheck_2995_;
goto v_resetjp_2965_;
}
else
{
lean_inc(v_a_2964_);
lean_dec(v___y_2963_);
v___x_2966_ = lean_box(0);
v_isShared_2967_ = v_isSharedCheck_2995_;
goto v_resetjp_2965_;
}
v_resetjp_2965_:
{
uint8_t v___x_2968_; uint8_t v___x_2969_; 
v___x_2968_ = 1;
v___x_2969_ = lean_unbox(v_a_2964_);
lean_dec(v_a_2964_);
if (v___x_2969_ == 0)
{
uint8_t v_epr_2970_; 
lean_del_object(v___x_2966_);
v_epr_2970_ = lean_ctor_get_uint8(v___y_2951_, sizeof(void*)*3 + 12);
if (v_epr_2970_ == 0)
{
uint8_t v_structures_2971_; uint8_t v_fixedInt_2972_; uint8_t v_enums_2973_; 
v_structures_2971_ = lean_ctor_get_uint8(v___y_2951_, sizeof(void*)*3 + 5);
v_fixedInt_2972_ = lean_ctor_get_uint8(v___y_2951_, sizeof(void*)*3 + 6);
v_enums_2973_ = lean_ctor_get_uint8(v___y_2951_, sizeof(void*)*3 + 7);
v___y_2763_ = v___x_2968_;
v___y_2764_ = v___y_2951_;
v_structures_2765_ = v_structures_2971_;
v_fixedInt_2766_ = v_fixedInt_2972_;
v_enums_2767_ = v_enums_2973_;
v___y_2768_ = v___y_2961_;
v___y_2769_ = v___y_2954_;
v___y_2770_ = v___y_2959_;
v___y_2771_ = v___y_2955_;
v___y_2772_ = v___y_2957_;
v___y_2773_ = v___y_2952_;
v___y_2774_ = v___y_2962_;
v___y_2775_ = v___y_2960_;
v___y_2776_ = v___y_2958_;
v___y_2777_ = v___y_2956_;
v___y_2778_ = v___y_2953_;
goto v___jp_2762_;
}
else
{
lean_object* v___x_2974_; lean_object* v_toCold_2975_; lean_object* v_options_2976_; uint8_t v_hasTrace_2977_; 
v___x_2974_ = l_Lean_Meta_Tactic_BVDecide_EPR_eprDetectPass;
v_toCold_2975_ = lean_ctor_get(v___y_2956_, 0);
v_options_2976_ = lean_ctor_get(v_toCold_2975_, 2);
v_hasTrace_2977_ = lean_ctor_get_uint8(v_options_2976_, sizeof(void*)*1);
if (v_hasTrace_2977_ == 0)
{
lean_object* v_run_x27_2978_; lean_object* v___x_2979_; 
v_run_x27_2978_ = lean_ctor_get(v___x_2974_, 1);
lean_inc_ref(v_run_x27_2978_);
lean_inc(v___y_2953_);
lean_inc_ref(v___y_2956_);
lean_inc(v___y_2958_);
lean_inc_ref(v___y_2960_);
lean_inc(v___y_2962_);
lean_inc_ref(v___y_2952_);
lean_inc(v___y_2957_);
lean_inc_ref(v___y_2955_);
lean_inc(v___y_2959_);
lean_inc(v___y_2954_);
lean_inc_ref(v___y_2961_);
v___x_2979_ = lean_apply_12(v_run_x27_2978_, v___y_2961_, v___y_2954_, v___y_2959_, v___y_2955_, v___y_2957_, v___y_2952_, v___y_2962_, v___y_2960_, v___y_2958_, v___y_2956_, v___y_2953_, lean_box(0));
v___y_2797_ = v___y_2952_;
v___y_2798_ = v___y_2954_;
v___y_2799_ = v___y_2959_;
v___y_2800_ = v___y_2961_;
v___y_2801_ = v___y_2960_;
v___y_2802_ = v___y_2962_;
v___y_2803_ = v___x_2968_;
v___y_2804_ = v___y_2951_;
v___y_2805_ = v___y_2953_;
v___y_2806_ = v___y_2955_;
v___y_2807_ = v___y_2957_;
v___y_2808_ = v___y_2956_;
v___y_2809_ = v___y_2958_;
v___y_2810_ = v___x_2979_;
goto v___jp_2796_;
}
else
{
lean_object* v_name_2980_; lean_object* v_run_x27_2981_; lean_object* v_inheritedTraceOptions_2982_; lean_object* v___f_2983_; lean_object* v___x_2984_; lean_object* v___x_2985_; lean_object* v___x_2986_; uint8_t v___x_2987_; 
v_name_2980_ = lean_ctor_get(v___x_2974_, 0);
v_run_x27_2981_ = lean_ctor_get(v___x_2974_, 1);
v_inheritedTraceOptions_2982_ = lean_ctor_get(v_toCold_2975_, 11);
lean_inc(v_name_2980_);
v___f_2983_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_2983_, 0, v_name_2980_);
v___x_2984_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_2985_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_2986_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_2987_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2982_, v_options_2976_, v___x_2986_);
if (v___x_2987_ == 0)
{
lean_object* v___x_2988_; uint8_t v___x_2989_; 
v___x_2988_ = l_Lean_trace_profiler;
v___x_2989_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_2976_, v___x_2988_);
if (v___x_2989_ == 0)
{
lean_object* v___x_2990_; 
lean_dec_ref(v___f_2983_);
lean_inc_ref(v_run_x27_2981_);
lean_inc(v___y_2953_);
lean_inc_ref(v___y_2956_);
lean_inc(v___y_2958_);
lean_inc_ref(v___y_2960_);
lean_inc(v___y_2962_);
lean_inc_ref(v___y_2952_);
lean_inc(v___y_2957_);
lean_inc_ref(v___y_2955_);
lean_inc(v___y_2959_);
lean_inc(v___y_2954_);
lean_inc_ref(v___y_2961_);
v___x_2990_ = lean_apply_12(v_run_x27_2981_, v___y_2961_, v___y_2954_, v___y_2959_, v___y_2955_, v___y_2957_, v___y_2952_, v___y_2962_, v___y_2960_, v___y_2958_, v___y_2956_, v___y_2953_, lean_box(0));
v___y_2797_ = v___y_2952_;
v___y_2798_ = v___y_2954_;
v___y_2799_ = v___y_2959_;
v___y_2800_ = v___y_2961_;
v___y_2801_ = v___y_2960_;
v___y_2802_ = v___y_2962_;
v___y_2803_ = v___x_2968_;
v___y_2804_ = v___y_2951_;
v___y_2805_ = v___y_2953_;
v___y_2806_ = v___y_2955_;
v___y_2807_ = v___y_2957_;
v___y_2808_ = v___y_2956_;
v___y_2809_ = v___y_2958_;
v___y_2810_ = v___x_2990_;
goto v___jp_2796_;
}
else
{
lean_inc_ref(v_run_x27_2981_);
v___y_2890_ = v___x_2984_;
v___y_2891_ = v___y_2952_;
v___y_2892_ = v_options_2976_;
v___y_2893_ = v___y_2954_;
v___y_2894_ = v___y_2959_;
v___y_2895_ = v___y_2960_;
v___y_2896_ = v___y_2961_;
v___y_2897_ = v_run_x27_2981_;
v___y_2898_ = v___x_2985_;
v___y_2899_ = v___y_2962_;
v___y_2900_ = v___y_2951_;
v___y_2901_ = v___x_2968_;
v___y_2902_ = v___y_2953_;
v___y_2903_ = v___y_2955_;
v___y_2904_ = v_hasTrace_2977_;
v___y_2905_ = v___y_2957_;
v___y_2906_ = v___y_2956_;
v___y_2907_ = v___y_2958_;
v___y_2908_ = v___f_2983_;
v___y_2909_ = v___x_2987_;
goto v___jp_2889_;
}
}
else
{
lean_inc_ref(v_run_x27_2981_);
v___y_2890_ = v___x_2984_;
v___y_2891_ = v___y_2952_;
v___y_2892_ = v_options_2976_;
v___y_2893_ = v___y_2954_;
v___y_2894_ = v___y_2959_;
v___y_2895_ = v___y_2960_;
v___y_2896_ = v___y_2961_;
v___y_2897_ = v_run_x27_2981_;
v___y_2898_ = v___x_2985_;
v___y_2899_ = v___y_2962_;
v___y_2900_ = v___y_2951_;
v___y_2901_ = v___x_2968_;
v___y_2902_ = v___y_2953_;
v___y_2903_ = v___y_2955_;
v___y_2904_ = v_hasTrace_2977_;
v___y_2905_ = v___y_2957_;
v___y_2906_ = v___y_2956_;
v___y_2907_ = v___y_2958_;
v___y_2908_ = v___f_2983_;
v___y_2909_ = v___x_2987_;
goto v___jp_2889_;
}
}
}
}
else
{
lean_object* v___x_2991_; lean_object* v___x_2993_; 
v___x_2991_ = lean_box(v___x_2968_);
if (v_isShared_2967_ == 0)
{
lean_ctor_set(v___x_2966_, 0, v___x_2991_);
v___x_2993_ = v___x_2966_;
goto v_reusejp_2992_;
}
else
{
lean_object* v_reuseFailAlloc_2994_; 
v_reuseFailAlloc_2994_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2994_, 0, v___x_2991_);
v___x_2993_ = v_reuseFailAlloc_2994_;
goto v_reusejp_2992_;
}
v_reusejp_2992_:
{
return v___x_2993_;
}
}
}
}
else
{
return v___y_2963_;
}
}
v___jp_2996_:
{
lean_object* v___x_3018_; double v___x_3019_; double v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; 
v___x_3018_ = lean_io_get_num_heartbeats();
v___x_3019_ = lean_float_of_nat(v___y_3000_);
lean_dec(v___y_3000_);
v___x_3020_ = lean_float_of_nat(v___x_3018_);
lean_dec(v___x_3018_);
v___x_3021_ = lean_box_float(v___x_3019_);
v___x_3022_ = lean_box_float(v___x_3020_);
v___x_3023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3023_, 0, v___x_3021_);
lean_ctor_set(v___x_3023_, 1, v___x_3022_);
v___x_3024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3024_, 0, v_a_3017_);
lean_ctor_set(v___x_3024_, 1, v___x_3023_);
lean_inc_ref(v___y_3013_);
lean_inc(v___y_3009_);
v___x_3025_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_3009_, v___y_2998_, v___y_3013_, v___y_3015_, v___y_3005_, v___y_3006_, v___y_3016_, v___x_3024_, v___y_3003_, v___y_2999_, v___y_3001_, v___y_3010_, v___y_3012_, v___y_2997_, v___y_3004_, v___y_3002_, v___y_3014_, v___y_3011_, v___y_3008_);
v___y_2951_ = v___y_3007_;
v___y_2952_ = v___y_2997_;
v___y_2953_ = v___y_3008_;
v___y_2954_ = v___y_2999_;
v___y_2955_ = v___y_3010_;
v___y_2956_ = v___y_3011_;
v___y_2957_ = v___y_3012_;
v___y_2958_ = v___y_3014_;
v___y_2959_ = v___y_3001_;
v___y_2960_ = v___y_3002_;
v___y_2961_ = v___y_3003_;
v___y_2962_ = v___y_3004_;
v___y_2963_ = v___x_3025_;
goto v___jp_2950_;
}
v___jp_3026_:
{
lean_object* v___x_3048_; double v___x_3049_; double v___x_3050_; double v___x_3051_; double v___x_3052_; double v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; 
v___x_3048_ = lean_io_mono_nanos_now();
v___x_3049_ = lean_float_of_nat(v___y_3044_);
lean_dec(v___y_3044_);
v___x_3050_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3051_ = lean_float_div(v___x_3049_, v___x_3050_);
v___x_3052_ = lean_float_of_nat(v___x_3048_);
lean_dec(v___x_3048_);
v___x_3053_ = lean_float_div(v___x_3052_, v___x_3050_);
v___x_3054_ = lean_box_float(v___x_3051_);
v___x_3055_ = lean_box_float(v___x_3053_);
v___x_3056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3056_, 0, v___x_3054_);
lean_ctor_set(v___x_3056_, 1, v___x_3055_);
v___x_3057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3057_, 0, v_a_3047_);
lean_ctor_set(v___x_3057_, 1, v___x_3056_);
lean_inc_ref(v___y_3042_);
lean_inc(v___y_3038_);
v___x_3058_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_3038_, v___y_3028_, v___y_3042_, v___y_3045_, v___y_3034_, v___y_3035_, v___y_3046_, v___x_3057_, v___y_3032_, v___y_3029_, v___y_3030_, v___y_3039_, v___y_3041_, v___y_3027_, v___y_3033_, v___y_3031_, v___y_3043_, v___y_3040_, v___y_3037_);
v___y_2951_ = v___y_3036_;
v___y_2952_ = v___y_3027_;
v___y_2953_ = v___y_3037_;
v___y_2954_ = v___y_3029_;
v___y_2955_ = v___y_3039_;
v___y_2956_ = v___y_3040_;
v___y_2957_ = v___y_3041_;
v___y_2958_ = v___y_3043_;
v___y_2959_ = v___y_3030_;
v___y_2960_ = v___y_3031_;
v___y_2961_ = v___y_3032_;
v___y_2962_ = v___y_3033_;
v___y_2963_ = v___x_3058_;
goto v___jp_2950_;
}
v___jp_3059_:
{
lean_object* v___x_3079_; lean_object* v_a_3080_; lean_object* v___x_3081_; uint8_t v___x_3082_; 
v___x_3079_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_3070_);
v_a_3080_ = lean_ctor_get(v___x_3079_, 0);
lean_inc(v_a_3080_);
lean_dec_ref(v___x_3079_);
v___x_3081_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3082_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_3078_, v___x_3081_);
if (v___x_3082_ == 0)
{
lean_object* v___x_3083_; lean_object* v___x_3084_; 
v___x_3083_ = lean_io_mono_nanos_now();
lean_inc(v___y_3070_);
lean_inc_ref(v___y_3074_);
lean_inc(v___y_3076_);
lean_inc_ref(v___y_3064_);
lean_inc(v___y_3067_);
lean_inc_ref(v___y_3060_);
lean_inc(v___y_3073_);
lean_inc_ref(v___y_3072_);
lean_inc(v___y_3063_);
lean_inc(v___y_3062_);
lean_inc_ref(v___y_3065_);
v___x_3084_ = lean_apply_12(v___y_3066_, v___y_3065_, v___y_3062_, v___y_3063_, v___y_3072_, v___y_3073_, v___y_3060_, v___y_3067_, v___y_3064_, v___y_3076_, v___y_3074_, v___y_3070_, lean_box(0));
if (lean_ptr_tag(v___x_3084_) == 0)
{
lean_object* v_a_3085_; lean_object* v___x_3087_; uint8_t v_isShared_3088_; uint8_t v_isSharedCheck_3092_; 
v_a_3085_ = lean_ctor_get(v___x_3084_, 0);
v_isSharedCheck_3092_ = !lean_is_exclusive(v___x_3084_);
if (v_isSharedCheck_3092_ == 0)
{
v___x_3087_ = v___x_3084_;
v_isShared_3088_ = v_isSharedCheck_3092_;
goto v_resetjp_3086_;
}
else
{
lean_inc(v_a_3085_);
lean_dec(v___x_3084_);
v___x_3087_ = lean_box(0);
v_isShared_3088_ = v_isSharedCheck_3092_;
goto v_resetjp_3086_;
}
v_resetjp_3086_:
{
lean_object* v___x_3090_; 
if (v_isShared_3088_ == 0)
{
lean_ctor_set_tag(v___x_3087_, 1);
v___x_3090_ = v___x_3087_;
goto v_reusejp_3089_;
}
else
{
lean_object* v_reuseFailAlloc_3091_; 
v_reuseFailAlloc_3091_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3091_, 0, v_a_3085_);
v___x_3090_ = v_reuseFailAlloc_3091_;
goto v_reusejp_3089_;
}
v_reusejp_3089_:
{
v___y_3027_ = v___y_3060_;
v___y_3028_ = v___y_3061_;
v___y_3029_ = v___y_3062_;
v___y_3030_ = v___y_3063_;
v___y_3031_ = v___y_3064_;
v___y_3032_ = v___y_3065_;
v___y_3033_ = v___y_3067_;
v___y_3034_ = v___y_3068_;
v___y_3035_ = v_a_3080_;
v___y_3036_ = v___y_3069_;
v___y_3037_ = v___y_3070_;
v___y_3038_ = v___y_3071_;
v___y_3039_ = v___y_3072_;
v___y_3040_ = v___y_3074_;
v___y_3041_ = v___y_3073_;
v___y_3042_ = v___y_3075_;
v___y_3043_ = v___y_3076_;
v___y_3044_ = v___x_3083_;
v___y_3045_ = v___y_3078_;
v___y_3046_ = v___y_3077_;
v_a_3047_ = v___x_3090_;
goto v___jp_3026_;
}
}
}
else
{
lean_object* v_a_3093_; lean_object* v___x_3095_; uint8_t v_isShared_3096_; uint8_t v_isSharedCheck_3100_; 
v_a_3093_ = lean_ctor_get(v___x_3084_, 0);
v_isSharedCheck_3100_ = !lean_is_exclusive(v___x_3084_);
if (v_isSharedCheck_3100_ == 0)
{
v___x_3095_ = v___x_3084_;
v_isShared_3096_ = v_isSharedCheck_3100_;
goto v_resetjp_3094_;
}
else
{
lean_inc(v_a_3093_);
lean_dec(v___x_3084_);
v___x_3095_ = lean_box(0);
v_isShared_3096_ = v_isSharedCheck_3100_;
goto v_resetjp_3094_;
}
v_resetjp_3094_:
{
lean_object* v___x_3098_; 
if (v_isShared_3096_ == 0)
{
lean_ctor_set_tag(v___x_3095_, 0);
v___x_3098_ = v___x_3095_;
goto v_reusejp_3097_;
}
else
{
lean_object* v_reuseFailAlloc_3099_; 
v_reuseFailAlloc_3099_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3099_, 0, v_a_3093_);
v___x_3098_ = v_reuseFailAlloc_3099_;
goto v_reusejp_3097_;
}
v_reusejp_3097_:
{
v___y_3027_ = v___y_3060_;
v___y_3028_ = v___y_3061_;
v___y_3029_ = v___y_3062_;
v___y_3030_ = v___y_3063_;
v___y_3031_ = v___y_3064_;
v___y_3032_ = v___y_3065_;
v___y_3033_ = v___y_3067_;
v___y_3034_ = v___y_3068_;
v___y_3035_ = v_a_3080_;
v___y_3036_ = v___y_3069_;
v___y_3037_ = v___y_3070_;
v___y_3038_ = v___y_3071_;
v___y_3039_ = v___y_3072_;
v___y_3040_ = v___y_3074_;
v___y_3041_ = v___y_3073_;
v___y_3042_ = v___y_3075_;
v___y_3043_ = v___y_3076_;
v___y_3044_ = v___x_3083_;
v___y_3045_ = v___y_3078_;
v___y_3046_ = v___y_3077_;
v_a_3047_ = v___x_3098_;
goto v___jp_3026_;
}
}
}
}
else
{
lean_object* v___x_3101_; lean_object* v___x_3102_; 
v___x_3101_ = lean_io_get_num_heartbeats();
lean_inc(v___y_3070_);
lean_inc_ref(v___y_3074_);
lean_inc(v___y_3076_);
lean_inc_ref(v___y_3064_);
lean_inc(v___y_3067_);
lean_inc_ref(v___y_3060_);
lean_inc(v___y_3073_);
lean_inc_ref(v___y_3072_);
lean_inc(v___y_3063_);
lean_inc(v___y_3062_);
lean_inc_ref(v___y_3065_);
v___x_3102_ = lean_apply_12(v___y_3066_, v___y_3065_, v___y_3062_, v___y_3063_, v___y_3072_, v___y_3073_, v___y_3060_, v___y_3067_, v___y_3064_, v___y_3076_, v___y_3074_, v___y_3070_, lean_box(0));
if (lean_ptr_tag(v___x_3102_) == 0)
{
lean_object* v_a_3103_; lean_object* v___x_3105_; uint8_t v_isShared_3106_; uint8_t v_isSharedCheck_3110_; 
v_a_3103_ = lean_ctor_get(v___x_3102_, 0);
v_isSharedCheck_3110_ = !lean_is_exclusive(v___x_3102_);
if (v_isSharedCheck_3110_ == 0)
{
v___x_3105_ = v___x_3102_;
v_isShared_3106_ = v_isSharedCheck_3110_;
goto v_resetjp_3104_;
}
else
{
lean_inc(v_a_3103_);
lean_dec(v___x_3102_);
v___x_3105_ = lean_box(0);
v_isShared_3106_ = v_isSharedCheck_3110_;
goto v_resetjp_3104_;
}
v_resetjp_3104_:
{
lean_object* v___x_3108_; 
if (v_isShared_3106_ == 0)
{
lean_ctor_set_tag(v___x_3105_, 1);
v___x_3108_ = v___x_3105_;
goto v_reusejp_3107_;
}
else
{
lean_object* v_reuseFailAlloc_3109_; 
v_reuseFailAlloc_3109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3109_, 0, v_a_3103_);
v___x_3108_ = v_reuseFailAlloc_3109_;
goto v_reusejp_3107_;
}
v_reusejp_3107_:
{
v___y_2997_ = v___y_3060_;
v___y_2998_ = v___y_3061_;
v___y_2999_ = v___y_3062_;
v___y_3000_ = v___x_3101_;
v___y_3001_ = v___y_3063_;
v___y_3002_ = v___y_3064_;
v___y_3003_ = v___y_3065_;
v___y_3004_ = v___y_3067_;
v___y_3005_ = v___y_3068_;
v___y_3006_ = v_a_3080_;
v___y_3007_ = v___y_3069_;
v___y_3008_ = v___y_3070_;
v___y_3009_ = v___y_3071_;
v___y_3010_ = v___y_3072_;
v___y_3011_ = v___y_3074_;
v___y_3012_ = v___y_3073_;
v___y_3013_ = v___y_3075_;
v___y_3014_ = v___y_3076_;
v___y_3015_ = v___y_3078_;
v___y_3016_ = v___y_3077_;
v_a_3017_ = v___x_3108_;
goto v___jp_2996_;
}
}
}
else
{
lean_object* v_a_3111_; lean_object* v___x_3113_; uint8_t v_isShared_3114_; uint8_t v_isSharedCheck_3118_; 
v_a_3111_ = lean_ctor_get(v___x_3102_, 0);
v_isSharedCheck_3118_ = !lean_is_exclusive(v___x_3102_);
if (v_isSharedCheck_3118_ == 0)
{
v___x_3113_ = v___x_3102_;
v_isShared_3114_ = v_isSharedCheck_3118_;
goto v_resetjp_3112_;
}
else
{
lean_inc(v_a_3111_);
lean_dec(v___x_3102_);
v___x_3113_ = lean_box(0);
v_isShared_3114_ = v_isSharedCheck_3118_;
goto v_resetjp_3112_;
}
v_resetjp_3112_:
{
lean_object* v___x_3116_; 
if (v_isShared_3114_ == 0)
{
lean_ctor_set_tag(v___x_3113_, 0);
v___x_3116_ = v___x_3113_;
goto v_reusejp_3115_;
}
else
{
lean_object* v_reuseFailAlloc_3117_; 
v_reuseFailAlloc_3117_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3117_, 0, v_a_3111_);
v___x_3116_ = v_reuseFailAlloc_3117_;
goto v_reusejp_3115_;
}
v_reusejp_3115_:
{
v___y_2997_ = v___y_3060_;
v___y_2998_ = v___y_3061_;
v___y_2999_ = v___y_3062_;
v___y_3000_ = v___x_3101_;
v___y_3001_ = v___y_3063_;
v___y_3002_ = v___y_3064_;
v___y_3003_ = v___y_3065_;
v___y_3004_ = v___y_3067_;
v___y_3005_ = v___y_3068_;
v___y_3006_ = v_a_3080_;
v___y_3007_ = v___y_3069_;
v___y_3008_ = v___y_3070_;
v___y_3009_ = v___y_3071_;
v___y_3010_ = v___y_3072_;
v___y_3011_ = v___y_3074_;
v___y_3012_ = v___y_3073_;
v___y_3013_ = v___y_3075_;
v___y_3014_ = v___y_3076_;
v___y_3015_ = v___y_3078_;
v___y_3016_ = v___y_3077_;
v_a_3017_ = v___x_3116_;
goto v___jp_2996_;
}
}
}
}
}
v___jp_3119_:
{
lean_object* v___x_3132_; lean_object* v_toCold_3133_; lean_object* v_options_3134_; uint8_t v_hasTrace_3135_; 
v___x_3132_ = l_Lean_Meta_Tactic_BVDecide_Normalize_reductionPass;
v_toCold_3133_ = lean_ctor_get(v___y_3130_, 0);
v_options_3134_ = lean_ctor_get(v_toCold_3133_, 2);
v_hasTrace_3135_ = lean_ctor_get_uint8(v_options_3134_, sizeof(void*)*1);
if (v_hasTrace_3135_ == 0)
{
lean_object* v_run_x27_3136_; lean_object* v___x_3137_; 
v_run_x27_3136_ = lean_ctor_get(v___x_3132_, 1);
lean_inc_ref(v_run_x27_3136_);
lean_inc(v___y_3131_);
lean_inc_ref(v___y_3130_);
lean_inc(v___y_3129_);
lean_inc_ref(v___y_3128_);
lean_inc(v___y_3127_);
lean_inc_ref(v___y_3126_);
lean_inc(v___y_3125_);
lean_inc_ref(v___y_3124_);
lean_inc(v___y_3123_);
lean_inc(v___y_3122_);
lean_inc_ref(v___y_3121_);
v___x_3137_ = lean_apply_12(v_run_x27_3136_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_, v___y_3125_, v___y_3126_, v___y_3127_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_, lean_box(0));
v___y_2951_ = v___y_3120_;
v___y_2952_ = v___y_3126_;
v___y_2953_ = v___y_3131_;
v___y_2954_ = v___y_3122_;
v___y_2955_ = v___y_3124_;
v___y_2956_ = v___y_3130_;
v___y_2957_ = v___y_3125_;
v___y_2958_ = v___y_3129_;
v___y_2959_ = v___y_3123_;
v___y_2960_ = v___y_3128_;
v___y_2961_ = v___y_3121_;
v___y_2962_ = v___y_3127_;
v___y_2963_ = v___x_3137_;
goto v___jp_2950_;
}
else
{
lean_object* v_name_3138_; lean_object* v_run_x27_3139_; lean_object* v_inheritedTraceOptions_3140_; lean_object* v___f_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; uint8_t v___x_3145_; 
v_name_3138_ = lean_ctor_get(v___x_3132_, 0);
v_run_x27_3139_ = lean_ctor_get(v___x_3132_, 1);
v_inheritedTraceOptions_3140_ = lean_ctor_get(v_toCold_3133_, 11);
lean_inc(v_name_3138_);
v___f_3141_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_3141_, 0, v_name_3138_);
v___x_3142_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_3143_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_3144_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_3145_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3140_, v_options_3134_, v___x_3144_);
if (v___x_3145_ == 0)
{
lean_object* v___x_3146_; uint8_t v___x_3147_; 
v___x_3146_ = l_Lean_trace_profiler;
v___x_3147_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_3134_, v___x_3146_);
if (v___x_3147_ == 0)
{
lean_object* v___x_3148_; 
lean_dec_ref(v___f_3141_);
lean_inc_ref(v_run_x27_3139_);
lean_inc(v___y_3131_);
lean_inc_ref(v___y_3130_);
lean_inc(v___y_3129_);
lean_inc_ref(v___y_3128_);
lean_inc(v___y_3127_);
lean_inc_ref(v___y_3126_);
lean_inc(v___y_3125_);
lean_inc_ref(v___y_3124_);
lean_inc(v___y_3123_);
lean_inc(v___y_3122_);
lean_inc_ref(v___y_3121_);
v___x_3148_ = lean_apply_12(v_run_x27_3139_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_, v___y_3125_, v___y_3126_, v___y_3127_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_, lean_box(0));
v___y_2951_ = v___y_3120_;
v___y_2952_ = v___y_3126_;
v___y_2953_ = v___y_3131_;
v___y_2954_ = v___y_3122_;
v___y_2955_ = v___y_3124_;
v___y_2956_ = v___y_3130_;
v___y_2957_ = v___y_3125_;
v___y_2958_ = v___y_3129_;
v___y_2959_ = v___y_3123_;
v___y_2960_ = v___y_3128_;
v___y_2961_ = v___y_3121_;
v___y_2962_ = v___y_3127_;
v___y_2963_ = v___x_3148_;
goto v___jp_2950_;
}
else
{
lean_inc_ref(v_run_x27_3139_);
v___y_3060_ = v___y_3126_;
v___y_3061_ = v_hasTrace_3135_;
v___y_3062_ = v___y_3122_;
v___y_3063_ = v___y_3123_;
v___y_3064_ = v___y_3128_;
v___y_3065_ = v___y_3121_;
v___y_3066_ = v_run_x27_3139_;
v___y_3067_ = v___y_3127_;
v___y_3068_ = v___x_3145_;
v___y_3069_ = v___y_3120_;
v___y_3070_ = v___y_3131_;
v___y_3071_ = v___x_3142_;
v___y_3072_ = v___y_3124_;
v___y_3073_ = v___y_3125_;
v___y_3074_ = v___y_3130_;
v___y_3075_ = v___x_3143_;
v___y_3076_ = v___y_3129_;
v___y_3077_ = v___f_3141_;
v___y_3078_ = v_options_3134_;
goto v___jp_3059_;
}
}
else
{
lean_inc_ref(v_run_x27_3139_);
v___y_3060_ = v___y_3126_;
v___y_3061_ = v_hasTrace_3135_;
v___y_3062_ = v___y_3122_;
v___y_3063_ = v___y_3123_;
v___y_3064_ = v___y_3128_;
v___y_3065_ = v___y_3121_;
v___y_3066_ = v_run_x27_3139_;
v___y_3067_ = v___y_3127_;
v___y_3068_ = v___x_3145_;
v___y_3069_ = v___y_3120_;
v___y_3070_ = v___y_3131_;
v___y_3071_ = v___x_3142_;
v___y_3072_ = v___y_3124_;
v___y_3073_ = v___y_3125_;
v___y_3074_ = v___y_3130_;
v___y_3075_ = v___x_3143_;
v___y_3076_ = v___y_3129_;
v___y_3077_ = v___f_3141_;
v___y_3078_ = v_options_3134_;
goto v___jp_3059_;
}
}
}
v___jp_3149_:
{
if (lean_ptr_tag(v___y_3163_) == 0)
{
lean_object* v_a_3164_; lean_object* v___x_3166_; uint8_t v_isShared_3167_; uint8_t v_isSharedCheck_3173_; 
v_a_3164_ = lean_ctor_get(v___y_3163_, 0);
v_isSharedCheck_3173_ = !lean_is_exclusive(v___y_3163_);
if (v_isSharedCheck_3173_ == 0)
{
v___x_3166_ = v___y_3163_;
v_isShared_3167_ = v_isSharedCheck_3173_;
goto v_resetjp_3165_;
}
else
{
lean_inc(v_a_3164_);
lean_dec(v___y_3163_);
v___x_3166_ = lean_box(0);
v_isShared_3167_ = v_isSharedCheck_3173_;
goto v_resetjp_3165_;
}
v_resetjp_3165_:
{
uint8_t v___x_3168_; 
v___x_3168_ = lean_unbox(v_a_3164_);
lean_dec(v_a_3164_);
if (v___x_3168_ == 0)
{
lean_del_object(v___x_3166_);
v___y_3120_ = v___y_3156_;
v___y_3121_ = v___y_3162_;
v___y_3122_ = v___y_3157_;
v___y_3123_ = v___y_3152_;
v___y_3124_ = v___y_3161_;
v___y_3125_ = v___y_3151_;
v___y_3126_ = v___y_3158_;
v___y_3127_ = v___y_3155_;
v___y_3128_ = v___y_3159_;
v___y_3129_ = v___y_3153_;
v___y_3130_ = v___y_3150_;
v___y_3131_ = v___y_3160_;
goto v___jp_3119_;
}
else
{
lean_object* v___x_3169_; lean_object* v___x_3171_; 
v___x_3169_ = lean_box(v___y_3154_);
if (v_isShared_3167_ == 0)
{
lean_ctor_set(v___x_3166_, 0, v___x_3169_);
v___x_3171_ = v___x_3166_;
goto v_reusejp_3170_;
}
else
{
lean_object* v_reuseFailAlloc_3172_; 
v_reuseFailAlloc_3172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3172_, 0, v___x_3169_);
v___x_3171_ = v_reuseFailAlloc_3172_;
goto v_reusejp_3170_;
}
v_reusejp_3170_:
{
return v___x_3171_;
}
}
}
}
else
{
return v___y_3163_;
}
}
v___jp_3174_:
{
lean_object* v___x_3197_; double v___x_3198_; double v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; 
v___x_3197_ = lean_io_get_num_heartbeats();
v___x_3198_ = lean_float_of_nat(v___y_3189_);
lean_dec(v___y_3189_);
v___x_3199_ = lean_float_of_nat(v___x_3197_);
lean_dec(v___x_3197_);
v___x_3200_ = lean_box_float(v___x_3198_);
v___x_3201_ = lean_box_float(v___x_3199_);
v___x_3202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3202_, 0, v___x_3200_);
lean_ctor_set(v___x_3202_, 1, v___x_3201_);
v___x_3203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3203_, 0, v_a_3196_);
lean_ctor_set(v___x_3203_, 1, v___x_3202_);
lean_inc_ref(v___y_3184_);
lean_inc(v___y_3176_);
v___x_3204_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_3176_, v___y_3178_, v___y_3184_, v___y_3177_, v___y_3186_, v___y_3191_, v___y_3183_, v___x_3203_, v___y_3195_, v___y_3190_, v___y_3180_, v___y_3194_, v___y_3179_, v___y_3188_, v___y_3185_, v___y_3192_, v___y_3182_, v___y_3175_, v___y_3193_);
v___y_3150_ = v___y_3175_;
v___y_3151_ = v___y_3179_;
v___y_3152_ = v___y_3180_;
v___y_3153_ = v___y_3182_;
v___y_3154_ = v___y_3181_;
v___y_3155_ = v___y_3185_;
v___y_3156_ = v___y_3187_;
v___y_3157_ = v___y_3190_;
v___y_3158_ = v___y_3188_;
v___y_3159_ = v___y_3192_;
v___y_3160_ = v___y_3193_;
v___y_3161_ = v___y_3194_;
v___y_3162_ = v___y_3195_;
v___y_3163_ = v___x_3204_;
goto v___jp_3149_;
}
v___jp_3205_:
{
lean_object* v___x_3228_; double v___x_3229_; double v___x_3230_; double v___x_3231_; double v___x_3232_; double v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; 
v___x_3228_ = lean_io_mono_nanos_now();
v___x_3229_ = lean_float_of_nat(v___y_3215_);
lean_dec(v___y_3215_);
v___x_3230_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3231_ = lean_float_div(v___x_3229_, v___x_3230_);
v___x_3232_ = lean_float_of_nat(v___x_3228_);
lean_dec(v___x_3228_);
v___x_3233_ = lean_float_div(v___x_3232_, v___x_3230_);
v___x_3234_ = lean_box_float(v___x_3231_);
v___x_3235_ = lean_box_float(v___x_3233_);
v___x_3236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3236_, 0, v___x_3234_);
lean_ctor_set(v___x_3236_, 1, v___x_3235_);
v___x_3237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3237_, 0, v_a_3227_);
lean_ctor_set(v___x_3237_, 1, v___x_3236_);
lean_inc_ref(v___y_3216_);
lean_inc(v___y_3207_);
v___x_3238_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___y_3207_, v___y_3209_, v___y_3216_, v___y_3208_, v___y_3218_, v___y_3222_, v___y_3214_, v___x_3237_, v___y_3226_, v___y_3221_, v___y_3211_, v___y_3225_, v___y_3210_, v___y_3220_, v___y_3217_, v___y_3223_, v___y_3213_, v___y_3206_, v___y_3224_);
v___y_3150_ = v___y_3206_;
v___y_3151_ = v___y_3210_;
v___y_3152_ = v___y_3211_;
v___y_3153_ = v___y_3213_;
v___y_3154_ = v___y_3212_;
v___y_3155_ = v___y_3217_;
v___y_3156_ = v___y_3219_;
v___y_3157_ = v___y_3221_;
v___y_3158_ = v___y_3220_;
v___y_3159_ = v___y_3223_;
v___y_3160_ = v___y_3224_;
v___y_3161_ = v___y_3225_;
v___y_3162_ = v___y_3226_;
v___y_3163_ = v___x_3238_;
goto v___jp_3149_;
}
v___jp_3239_:
{
lean_object* v___x_3260_; lean_object* v_a_3261_; lean_object* v___x_3262_; uint8_t v___x_3263_; 
v___x_3260_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v___y_3257_);
v_a_3261_ = lean_ctor_get(v___x_3260_, 0);
lean_inc(v_a_3261_);
lean_dec_ref(v___x_3260_);
v___x_3262_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3263_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v___y_3242_, v___x_3262_);
if (v___x_3263_ == 0)
{
lean_object* v___x_3264_; lean_object* v___x_3265_; 
v___x_3264_ = lean_io_mono_nanos_now();
lean_inc(v___y_3257_);
lean_inc_ref(v___y_3240_);
lean_inc(v___y_3247_);
lean_inc_ref(v___y_3256_);
lean_inc(v___y_3250_);
lean_inc_ref(v___y_3255_);
lean_inc(v___y_3244_);
lean_inc_ref(v___y_3258_);
lean_inc(v___y_3245_);
lean_inc(v___y_3254_);
lean_inc_ref(v___y_3259_);
v___x_3265_ = lean_apply_12(v___y_3251_, v___y_3259_, v___y_3254_, v___y_3245_, v___y_3258_, v___y_3244_, v___y_3255_, v___y_3250_, v___y_3256_, v___y_3247_, v___y_3240_, v___y_3257_, lean_box(0));
if (lean_ptr_tag(v___x_3265_) == 0)
{
lean_object* v_a_3266_; lean_object* v___x_3268_; uint8_t v_isShared_3269_; uint8_t v_isSharedCheck_3273_; 
v_a_3266_ = lean_ctor_get(v___x_3265_, 0);
v_isSharedCheck_3273_ = !lean_is_exclusive(v___x_3265_);
if (v_isSharedCheck_3273_ == 0)
{
v___x_3268_ = v___x_3265_;
v_isShared_3269_ = v_isSharedCheck_3273_;
goto v_resetjp_3267_;
}
else
{
lean_inc(v_a_3266_);
lean_dec(v___x_3265_);
v___x_3268_ = lean_box(0);
v_isShared_3269_ = v_isSharedCheck_3273_;
goto v_resetjp_3267_;
}
v_resetjp_3267_:
{
lean_object* v___x_3271_; 
if (v_isShared_3269_ == 0)
{
lean_ctor_set_tag(v___x_3268_, 1);
v___x_3271_ = v___x_3268_;
goto v_reusejp_3270_;
}
else
{
lean_object* v_reuseFailAlloc_3272_; 
v_reuseFailAlloc_3272_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3272_, 0, v_a_3266_);
v___x_3271_ = v_reuseFailAlloc_3272_;
goto v_reusejp_3270_;
}
v_reusejp_3270_:
{
v___y_3206_ = v___y_3240_;
v___y_3207_ = v___y_3241_;
v___y_3208_ = v___y_3242_;
v___y_3209_ = v___y_3243_;
v___y_3210_ = v___y_3244_;
v___y_3211_ = v___y_3245_;
v___y_3212_ = v___y_3246_;
v___y_3213_ = v___y_3247_;
v___y_3214_ = v___y_3248_;
v___y_3215_ = v___x_3264_;
v___y_3216_ = v___y_3249_;
v___y_3217_ = v___y_3250_;
v___y_3218_ = v___y_3252_;
v___y_3219_ = v___y_3253_;
v___y_3220_ = v___y_3255_;
v___y_3221_ = v___y_3254_;
v___y_3222_ = v_a_3261_;
v___y_3223_ = v___y_3256_;
v___y_3224_ = v___y_3257_;
v___y_3225_ = v___y_3258_;
v___y_3226_ = v___y_3259_;
v_a_3227_ = v___x_3271_;
goto v___jp_3205_;
}
}
}
else
{
lean_object* v_a_3274_; lean_object* v___x_3276_; uint8_t v_isShared_3277_; uint8_t v_isSharedCheck_3281_; 
v_a_3274_ = lean_ctor_get(v___x_3265_, 0);
v_isSharedCheck_3281_ = !lean_is_exclusive(v___x_3265_);
if (v_isSharedCheck_3281_ == 0)
{
v___x_3276_ = v___x_3265_;
v_isShared_3277_ = v_isSharedCheck_3281_;
goto v_resetjp_3275_;
}
else
{
lean_inc(v_a_3274_);
lean_dec(v___x_3265_);
v___x_3276_ = lean_box(0);
v_isShared_3277_ = v_isSharedCheck_3281_;
goto v_resetjp_3275_;
}
v_resetjp_3275_:
{
lean_object* v___x_3279_; 
if (v_isShared_3277_ == 0)
{
lean_ctor_set_tag(v___x_3276_, 0);
v___x_3279_ = v___x_3276_;
goto v_reusejp_3278_;
}
else
{
lean_object* v_reuseFailAlloc_3280_; 
v_reuseFailAlloc_3280_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3280_, 0, v_a_3274_);
v___x_3279_ = v_reuseFailAlloc_3280_;
goto v_reusejp_3278_;
}
v_reusejp_3278_:
{
v___y_3206_ = v___y_3240_;
v___y_3207_ = v___y_3241_;
v___y_3208_ = v___y_3242_;
v___y_3209_ = v___y_3243_;
v___y_3210_ = v___y_3244_;
v___y_3211_ = v___y_3245_;
v___y_3212_ = v___y_3246_;
v___y_3213_ = v___y_3247_;
v___y_3214_ = v___y_3248_;
v___y_3215_ = v___x_3264_;
v___y_3216_ = v___y_3249_;
v___y_3217_ = v___y_3250_;
v___y_3218_ = v___y_3252_;
v___y_3219_ = v___y_3253_;
v___y_3220_ = v___y_3255_;
v___y_3221_ = v___y_3254_;
v___y_3222_ = v_a_3261_;
v___y_3223_ = v___y_3256_;
v___y_3224_ = v___y_3257_;
v___y_3225_ = v___y_3258_;
v___y_3226_ = v___y_3259_;
v_a_3227_ = v___x_3279_;
goto v___jp_3205_;
}
}
}
}
else
{
lean_object* v___x_3282_; lean_object* v___x_3283_; 
v___x_3282_ = lean_io_get_num_heartbeats();
lean_inc(v___y_3257_);
lean_inc_ref(v___y_3240_);
lean_inc(v___y_3247_);
lean_inc_ref(v___y_3256_);
lean_inc(v___y_3250_);
lean_inc_ref(v___y_3255_);
lean_inc(v___y_3244_);
lean_inc_ref(v___y_3258_);
lean_inc(v___y_3245_);
lean_inc(v___y_3254_);
lean_inc_ref(v___y_3259_);
v___x_3283_ = lean_apply_12(v___y_3251_, v___y_3259_, v___y_3254_, v___y_3245_, v___y_3258_, v___y_3244_, v___y_3255_, v___y_3250_, v___y_3256_, v___y_3247_, v___y_3240_, v___y_3257_, lean_box(0));
if (lean_ptr_tag(v___x_3283_) == 0)
{
lean_object* v_a_3284_; lean_object* v___x_3286_; uint8_t v_isShared_3287_; uint8_t v_isSharedCheck_3291_; 
v_a_3284_ = lean_ctor_get(v___x_3283_, 0);
v_isSharedCheck_3291_ = !lean_is_exclusive(v___x_3283_);
if (v_isSharedCheck_3291_ == 0)
{
v___x_3286_ = v___x_3283_;
v_isShared_3287_ = v_isSharedCheck_3291_;
goto v_resetjp_3285_;
}
else
{
lean_inc(v_a_3284_);
lean_dec(v___x_3283_);
v___x_3286_ = lean_box(0);
v_isShared_3287_ = v_isSharedCheck_3291_;
goto v_resetjp_3285_;
}
v_resetjp_3285_:
{
lean_object* v___x_3289_; 
if (v_isShared_3287_ == 0)
{
lean_ctor_set_tag(v___x_3286_, 1);
v___x_3289_ = v___x_3286_;
goto v_reusejp_3288_;
}
else
{
lean_object* v_reuseFailAlloc_3290_; 
v_reuseFailAlloc_3290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3290_, 0, v_a_3284_);
v___x_3289_ = v_reuseFailAlloc_3290_;
goto v_reusejp_3288_;
}
v_reusejp_3288_:
{
v___y_3175_ = v___y_3240_;
v___y_3176_ = v___y_3241_;
v___y_3177_ = v___y_3242_;
v___y_3178_ = v___y_3243_;
v___y_3179_ = v___y_3244_;
v___y_3180_ = v___y_3245_;
v___y_3181_ = v___y_3246_;
v___y_3182_ = v___y_3247_;
v___y_3183_ = v___y_3248_;
v___y_3184_ = v___y_3249_;
v___y_3185_ = v___y_3250_;
v___y_3186_ = v___y_3252_;
v___y_3187_ = v___y_3253_;
v___y_3188_ = v___y_3255_;
v___y_3189_ = v___x_3282_;
v___y_3190_ = v___y_3254_;
v___y_3191_ = v_a_3261_;
v___y_3192_ = v___y_3256_;
v___y_3193_ = v___y_3257_;
v___y_3194_ = v___y_3258_;
v___y_3195_ = v___y_3259_;
v_a_3196_ = v___x_3289_;
goto v___jp_3174_;
}
}
}
else
{
lean_object* v_a_3292_; lean_object* v___x_3294_; uint8_t v_isShared_3295_; uint8_t v_isSharedCheck_3299_; 
v_a_3292_ = lean_ctor_get(v___x_3283_, 0);
v_isSharedCheck_3299_ = !lean_is_exclusive(v___x_3283_);
if (v_isSharedCheck_3299_ == 0)
{
v___x_3294_ = v___x_3283_;
v_isShared_3295_ = v_isSharedCheck_3299_;
goto v_resetjp_3293_;
}
else
{
lean_inc(v_a_3292_);
lean_dec(v___x_3283_);
v___x_3294_ = lean_box(0);
v_isShared_3295_ = v_isSharedCheck_3299_;
goto v_resetjp_3293_;
}
v_resetjp_3293_:
{
lean_object* v___x_3297_; 
if (v_isShared_3295_ == 0)
{
lean_ctor_set_tag(v___x_3294_, 0);
v___x_3297_ = v___x_3294_;
goto v_reusejp_3296_;
}
else
{
lean_object* v_reuseFailAlloc_3298_; 
v_reuseFailAlloc_3298_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3298_, 0, v_a_3292_);
v___x_3297_ = v_reuseFailAlloc_3298_;
goto v_reusejp_3296_;
}
v_reusejp_3296_:
{
v___y_3175_ = v___y_3240_;
v___y_3176_ = v___y_3241_;
v___y_3177_ = v___y_3242_;
v___y_3178_ = v___y_3243_;
v___y_3179_ = v___y_3244_;
v___y_3180_ = v___y_3245_;
v___y_3181_ = v___y_3246_;
v___y_3182_ = v___y_3247_;
v___y_3183_ = v___y_3248_;
v___y_3184_ = v___y_3249_;
v___y_3185_ = v___y_3250_;
v___y_3186_ = v___y_3252_;
v___y_3187_ = v___y_3253_;
v___y_3188_ = v___y_3255_;
v___y_3189_ = v___x_3282_;
v___y_3190_ = v___y_3254_;
v___y_3191_ = v_a_3261_;
v___y_3192_ = v___y_3256_;
v___y_3193_ = v___y_3257_;
v___y_3194_ = v___y_3258_;
v___y_3195_ = v___y_3259_;
v_a_3196_ = v___x_3297_;
goto v___jp_3174_;
}
}
}
}
}
v___jp_3300_:
{
lean_object* v___x_3313_; lean_object* v_toCold_3314_; lean_object* v_options_3315_; lean_object* v_name_3316_; lean_object* v_run_x27_3317_; lean_object* v_inheritedTraceOptions_3318_; uint8_t v_hasTrace_3319_; uint8_t v___x_3320_; 
v___x_3313_ = l_Lean_Meta_Tactic_BVDecide_Normalize_typeAnalysisPass;
v_toCold_3314_ = lean_ctor_get(v___y_3301_, 0);
v_options_3315_ = lean_ctor_get(v_toCold_3314_, 2);
v_name_3316_ = lean_ctor_get(v___x_3313_, 0);
v_run_x27_3317_ = lean_ctor_get(v___x_3313_, 1);
v_inheritedTraceOptions_3318_ = lean_ctor_get(v_toCold_3314_, 11);
v_hasTrace_3319_ = lean_ctor_get_uint8(v_options_3315_, sizeof(void*)*1);
v___x_3320_ = 1;
if (v_hasTrace_3319_ == 0)
{
lean_object* v___x_3321_; 
lean_inc_ref(v_run_x27_3317_);
lean_inc(v___y_3310_);
lean_inc_ref(v___y_3301_);
lean_inc(v___y_3304_);
lean_inc_ref(v___y_3309_);
lean_inc(v___y_3305_);
lean_inc_ref(v___y_3308_);
lean_inc(v___y_3302_);
lean_inc_ref(v___y_3311_);
lean_inc(v___y_3303_);
lean_inc(v___y_3307_);
lean_inc_ref(v___y_3312_);
v___x_3321_ = lean_apply_12(v_run_x27_3317_, v___y_3312_, v___y_3307_, v___y_3303_, v___y_3311_, v___y_3302_, v___y_3308_, v___y_3305_, v___y_3309_, v___y_3304_, v___y_3301_, v___y_3310_, lean_box(0));
v___y_3150_ = v___y_3301_;
v___y_3151_ = v___y_3302_;
v___y_3152_ = v___y_3303_;
v___y_3153_ = v___y_3304_;
v___y_3154_ = v___x_3320_;
v___y_3155_ = v___y_3305_;
v___y_3156_ = v___y_3306_;
v___y_3157_ = v___y_3307_;
v___y_3158_ = v___y_3308_;
v___y_3159_ = v___y_3309_;
v___y_3160_ = v___y_3310_;
v___y_3161_ = v___y_3311_;
v___y_3162_ = v___y_3312_;
v___y_3163_ = v___x_3321_;
goto v___jp_3149_;
}
else
{
lean_object* v___f_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; uint8_t v___x_3326_; 
lean_inc(v_name_3316_);
v___f_3322_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___lam__0___boxed), 14, 1);
lean_closure_set(v___f_3322_, 0, v_name_3316_);
v___x_3323_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_3324_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_3325_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_3326_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3318_, v_options_3315_, v___x_3325_);
if (v___x_3326_ == 0)
{
lean_object* v___x_3327_; uint8_t v___x_3328_; 
v___x_3327_ = l_Lean_trace_profiler;
v___x_3328_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_3315_, v___x_3327_);
if (v___x_3328_ == 0)
{
lean_object* v___x_3329_; 
lean_dec_ref(v___f_3322_);
lean_inc_ref(v_run_x27_3317_);
lean_inc(v___y_3310_);
lean_inc_ref(v___y_3301_);
lean_inc(v___y_3304_);
lean_inc_ref(v___y_3309_);
lean_inc(v___y_3305_);
lean_inc_ref(v___y_3308_);
lean_inc(v___y_3302_);
lean_inc_ref(v___y_3311_);
lean_inc(v___y_3303_);
lean_inc(v___y_3307_);
lean_inc_ref(v___y_3312_);
v___x_3329_ = lean_apply_12(v_run_x27_3317_, v___y_3312_, v___y_3307_, v___y_3303_, v___y_3311_, v___y_3302_, v___y_3308_, v___y_3305_, v___y_3309_, v___y_3304_, v___y_3301_, v___y_3310_, lean_box(0));
v___y_3150_ = v___y_3301_;
v___y_3151_ = v___y_3302_;
v___y_3152_ = v___y_3303_;
v___y_3153_ = v___y_3304_;
v___y_3154_ = v___x_3320_;
v___y_3155_ = v___y_3305_;
v___y_3156_ = v___y_3306_;
v___y_3157_ = v___y_3307_;
v___y_3158_ = v___y_3308_;
v___y_3159_ = v___y_3309_;
v___y_3160_ = v___y_3310_;
v___y_3161_ = v___y_3311_;
v___y_3162_ = v___y_3312_;
v___y_3163_ = v___x_3329_;
goto v___jp_3149_;
}
else
{
lean_inc_ref(v_run_x27_3317_);
v___y_3240_ = v___y_3301_;
v___y_3241_ = v___x_3323_;
v___y_3242_ = v_options_3315_;
v___y_3243_ = v_hasTrace_3319_;
v___y_3244_ = v___y_3302_;
v___y_3245_ = v___y_3303_;
v___y_3246_ = v___x_3320_;
v___y_3247_ = v___y_3304_;
v___y_3248_ = v___f_3322_;
v___y_3249_ = v___x_3324_;
v___y_3250_ = v___y_3305_;
v___y_3251_ = v_run_x27_3317_;
v___y_3252_ = v___x_3326_;
v___y_3253_ = v___y_3306_;
v___y_3254_ = v___y_3307_;
v___y_3255_ = v___y_3308_;
v___y_3256_ = v___y_3309_;
v___y_3257_ = v___y_3310_;
v___y_3258_ = v___y_3311_;
v___y_3259_ = v___y_3312_;
goto v___jp_3239_;
}
}
else
{
lean_inc_ref(v_run_x27_3317_);
v___y_3240_ = v___y_3301_;
v___y_3241_ = v___x_3323_;
v___y_3242_ = v_options_3315_;
v___y_3243_ = v_hasTrace_3319_;
v___y_3244_ = v___y_3302_;
v___y_3245_ = v___y_3303_;
v___y_3246_ = v___x_3320_;
v___y_3247_ = v___y_3304_;
v___y_3248_ = v___f_3322_;
v___y_3249_ = v___x_3324_;
v___y_3250_ = v___y_3305_;
v___y_3251_ = v_run_x27_3317_;
v___y_3252_ = v___x_3326_;
v___y_3253_ = v___y_3306_;
v___y_3254_ = v___y_3307_;
v___y_3255_ = v___y_3308_;
v___y_3256_ = v___y_3309_;
v___y_3257_ = v___y_3310_;
v___y_3258_ = v___y_3311_;
v___y_3259_ = v___y_3312_;
goto v___jp_3239_;
}
}
}
v___jp_3330_:
{
lean_object* v_config_3342_; uint8_t v_structures_3343_; 
v_config_3342_ = lean_ctor_get(v___y_3331_, 0);
v_structures_3343_ = lean_ctor_get_uint8(v_config_3342_, sizeof(void*)*3 + 5);
if (v_structures_3343_ == 0)
{
uint8_t v_enums_3344_; 
v_enums_3344_ = lean_ctor_get_uint8(v_config_3342_, sizeof(void*)*3 + 7);
if (v_enums_3344_ == 0)
{
v___y_3120_ = v_config_3342_;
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
v___y_3131_ = v___y_3341_;
goto v___jp_3119_;
}
else
{
v___y_3301_ = v___y_3340_;
v___y_3302_ = v___y_3335_;
v___y_3303_ = v___y_3333_;
v___y_3304_ = v___y_3339_;
v___y_3305_ = v___y_3337_;
v___y_3306_ = v_config_3342_;
v___y_3307_ = v___y_3332_;
v___y_3308_ = v___y_3336_;
v___y_3309_ = v___y_3338_;
v___y_3310_ = v___y_3341_;
v___y_3311_ = v___y_3334_;
v___y_3312_ = v___y_3331_;
goto v___jp_3300_;
}
}
else
{
v___y_3301_ = v___y_3340_;
v___y_3302_ = v___y_3335_;
v___y_3303_ = v___y_3333_;
v___y_3304_ = v___y_3339_;
v___y_3305_ = v___y_3337_;
v___y_3306_ = v_config_3342_;
v___y_3307_ = v___y_3332_;
v___y_3308_ = v___y_3336_;
v___y_3309_ = v___y_3338_;
v___y_3310_ = v___y_3341_;
v___y_3311_ = v___y_3334_;
v___y_3312_ = v___y_3331_;
goto v___jp_3300_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___boxed(lean_object* v_a_3362_, lean_object* v_a_3363_, lean_object* v_a_3364_, lean_object* v_a_3365_, lean_object* v_a_3366_, lean_object* v_a_3367_, lean_object* v_a_3368_, lean_object* v_a_3369_, lean_object* v_a_3370_, lean_object* v_a_3371_, lean_object* v_a_3372_, lean_object* v_a_3373_){
_start:
{
lean_object* v_res_3374_; 
v_res_3374_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline(v_a_3362_, v_a_3363_, v_a_3364_, v_a_3365_, v_a_3366_, v_a_3367_, v_a_3368_, v_a_3369_, v_a_3370_, v_a_3371_, v_a_3372_);
lean_dec(v_a_3372_);
lean_dec_ref(v_a_3371_);
lean_dec(v_a_3370_);
lean_dec_ref(v_a_3369_);
lean_dec(v_a_3368_);
lean_dec_ref(v_a_3367_);
lean_dec(v_a_3366_);
lean_dec_ref(v_a_3365_);
lean_dec(v_a_3364_);
lean_dec(v_a_3363_);
lean_dec_ref(v_a_3362_);
return v_res_3374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0(lean_object* v_____r_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_, lean_object* v___y_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_){
_start:
{
lean_object* v___x_3388_; lean_object* v___x_3389_; 
v___x_3388_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___boxed), 12, 0);
v___x_3389_ = l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_withCaches___redArg(v___x_3388_, v___y_3376_, v___y_3377_, v___y_3378_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_, v___y_3384_, v___y_3385_, v___y_3386_);
return v___x_3389_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0___boxed(lean_object* v_____r_3390_, lean_object* v___y_3391_, lean_object* v___y_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_){
_start:
{
lean_object* v_res_3403_; 
v_res_3403_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__0(v_____r_3390_, v___y_3391_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_, v___y_3397_, v___y_3398_, v___y_3399_, v___y_3400_, v___y_3401_);
lean_dec(v___y_3401_);
lean_dec_ref(v___y_3400_);
lean_dec(v___y_3399_);
lean_dec_ref(v___y_3398_);
lean_dec(v___y_3397_);
lean_dec_ref(v___y_3396_);
lean_dec(v___y_3395_);
lean_dec_ref(v___y_3394_);
lean_dec(v___y_3393_);
lean_dec(v___y_3392_);
lean_dec_ref(v___y_3391_);
return v_res_3403_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(lean_object* v_hyps_x3f_3404_, lean_object* v___f_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_){
_start:
{
if (lean_obj_tag(v_hyps_x3f_3404_) == 1)
{
lean_object* v_val_3418_; lean_object* v___x_3419_; lean_object* v_caches_3420_; lean_object* v_typeAnalysis_3421_; lean_object* v_target_3422_; uint8_t v_didChange_3423_; lean_object* v_eprBvProblem_3424_; lean_object* v___x_3426_; uint8_t v_isShared_3427_; uint8_t v_isSharedCheck_3434_; 
v_val_3418_ = lean_ctor_get(v_hyps_x3f_3404_, 0);
v___x_3419_ = lean_st_ref_take(v___y_3407_);
v_caches_3420_ = lean_ctor_get(v___x_3419_, 0);
v_typeAnalysis_3421_ = lean_ctor_get(v___x_3419_, 1);
v_target_3422_ = lean_ctor_get(v___x_3419_, 2);
v_didChange_3423_ = lean_ctor_get_uint8(v___x_3419_, sizeof(void*)*5);
v_eprBvProblem_3424_ = lean_ctor_get(v___x_3419_, 4);
v_isSharedCheck_3434_ = !lean_is_exclusive(v___x_3419_);
if (v_isSharedCheck_3434_ == 0)
{
lean_object* v_unused_3435_; 
v_unused_3435_ = lean_ctor_get(v___x_3419_, 3);
lean_dec(v_unused_3435_);
v___x_3426_ = v___x_3419_;
v_isShared_3427_ = v_isSharedCheck_3434_;
goto v_resetjp_3425_;
}
else
{
lean_inc(v_eprBvProblem_3424_);
lean_inc(v_target_3422_);
lean_inc(v_typeAnalysis_3421_);
lean_inc(v_caches_3420_);
lean_dec(v___x_3419_);
v___x_3426_ = lean_box(0);
v_isShared_3427_ = v_isSharedCheck_3434_;
goto v_resetjp_3425_;
}
v_resetjp_3425_:
{
lean_object* v___x_3428_; lean_object* v___x_3430_; 
v___x_3428_ = lean_box(0);
lean_inc(v_val_3418_);
if (v_isShared_3427_ == 0)
{
lean_ctor_set(v___x_3426_, 3, v_val_3418_);
v___x_3430_ = v___x_3426_;
goto v_reusejp_3429_;
}
else
{
lean_object* v_reuseFailAlloc_3433_; 
v_reuseFailAlloc_3433_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_3433_, 0, v_caches_3420_);
lean_ctor_set(v_reuseFailAlloc_3433_, 1, v_typeAnalysis_3421_);
lean_ctor_set(v_reuseFailAlloc_3433_, 2, v_target_3422_);
lean_ctor_set(v_reuseFailAlloc_3433_, 3, v_val_3418_);
lean_ctor_set(v_reuseFailAlloc_3433_, 4, v_eprBvProblem_3424_);
lean_ctor_set_uint8(v_reuseFailAlloc_3433_, sizeof(void*)*5, v_didChange_3423_);
v___x_3430_ = v_reuseFailAlloc_3433_;
goto v_reusejp_3429_;
}
v_reusejp_3429_:
{
lean_object* v___x_3431_; lean_object* v___x_3432_; 
v___x_3431_ = lean_st_ref_put(v___y_3407_, v___x_3430_);
lean_inc(v___y_3416_);
lean_inc_ref(v___y_3415_);
lean_inc(v___y_3414_);
lean_inc_ref(v___y_3413_);
lean_inc(v___y_3412_);
lean_inc_ref(v___y_3411_);
lean_inc(v___y_3410_);
lean_inc_ref(v___y_3409_);
lean_inc(v___y_3408_);
lean_inc(v___y_3407_);
lean_inc_ref(v___y_3406_);
v___x_3432_ = lean_apply_13(v___f_3405_, v___x_3428_, v___y_3406_, v___y_3407_, v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, lean_box(0));
return v___x_3432_;
}
}
}
else
{
lean_object* v___x_3436_; 
v___x_3436_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps(v___y_3406_, v___y_3407_, v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_);
if (lean_ptr_tag(v___x_3436_) == 0)
{
lean_object* v_a_3437_; uint8_t v___x_3438_; 
v_a_3437_ = lean_ctor_get(v___x_3436_, 0);
v___x_3438_ = lean_unbox(v_a_3437_);
if (v___x_3438_ == 0)
{
lean_object* v___x_3439_; lean_object* v___x_3440_; 
lean_dec_ref_known(v___x_3436_, 1);
v___x_3439_ = lean_box(0);
lean_inc(v___y_3416_);
lean_inc_ref(v___y_3415_);
lean_inc(v___y_3414_);
lean_inc_ref(v___y_3413_);
lean_inc(v___y_3412_);
lean_inc_ref(v___y_3411_);
lean_inc(v___y_3410_);
lean_inc_ref(v___y_3409_);
lean_inc(v___y_3408_);
lean_inc(v___y_3407_);
lean_inc_ref(v___y_3406_);
v___x_3440_ = lean_apply_13(v___f_3405_, v___x_3439_, v___y_3406_, v___y_3407_, v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, lean_box(0));
return v___x_3440_;
}
else
{
lean_dec_ref(v___f_3405_);
return v___x_3436_;
}
}
else
{
lean_dec_ref(v___f_3405_);
return v___x_3436_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1___boxed(lean_object* v_hyps_x3f_3441_, lean_object* v___f_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_, lean_object* v___y_3454_){
_start:
{
lean_object* v_res_3455_; 
v_res_3455_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3441_, v___f_3442_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_, v___y_3451_, v___y_3452_, v___y_3453_);
lean_dec(v___y_3453_);
lean_dec_ref(v___y_3452_);
lean_dec(v___y_3451_);
lean_dec_ref(v___y_3450_);
lean_dec(v___y_3449_);
lean_dec_ref(v___y_3448_);
lean_dec(v___y_3447_);
lean_dec_ref(v___y_3446_);
lean_dec(v___y_3445_);
lean_dec(v___y_3444_);
lean_dec_ref(v___y_3443_);
lean_dec(v_hyps_x3f_3441_);
return v_res_3455_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2(void){
_start:
{
lean_object* v___x_3459_; lean_object* v___x_3460_; 
v___x_3459_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__1));
v___x_3460_ = l_Lean_MessageData_ofFormat(v___x_3459_);
return v___x_3460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2(lean_object* v_x_3461_, lean_object* v___y_3462_, lean_object* v___y_3463_, lean_object* v___y_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_, lean_object* v___y_3472_){
_start:
{
lean_object* v___x_3474_; lean_object* v___x_3475_; 
v___x_3474_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___closed__2);
v___x_3475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3475_, 0, v___x_3474_);
return v___x_3475_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2___boxed(lean_object* v_x_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_){
_start:
{
lean_object* v_res_3489_; 
v_res_3489_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__2(v_x_3476_, v___y_3477_, v___y_3478_, v___y_3479_, v___y_3480_, v___y_3481_, v___y_3482_, v___y_3483_, v___y_3484_, v___y_3485_, v___y_3486_, v___y_3487_);
lean_dec(v___y_3487_);
lean_dec_ref(v___y_3486_);
lean_dec(v___y_3485_);
lean_dec_ref(v___y_3484_);
lean_dec(v___y_3483_);
lean_dec_ref(v___y_3482_);
lean_dec(v___y_3481_);
lean_dec_ref(v___y_3480_);
lean_dec(v___y_3479_);
lean_dec(v___y_3478_);
lean_dec_ref(v___y_3477_);
lean_dec_ref(v_x_3476_);
return v_res_3489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(lean_object* v_hyps_x3f_3492_, lean_object* v_a_3493_, lean_object* v_a_3494_, lean_object* v_a_3495_, lean_object* v_a_3496_, lean_object* v_a_3497_, lean_object* v_a_3498_, lean_object* v_a_3499_, lean_object* v_a_3500_, lean_object* v_a_3501_, lean_object* v_a_3502_, lean_object* v_a_3503_){
_start:
{
lean_object* v_toCold_3505_; lean_object* v_options_3506_; lean_object* v_inheritedTraceOptions_3507_; uint8_t v_hasTrace_3508_; lean_object* v___f_3509_; 
v_toCold_3505_ = lean_ctor_get(v_a_3502_, 0);
v_options_3506_ = lean_ctor_get(v_toCold_3505_, 2);
v_inheritedTraceOptions_3507_ = lean_ctor_get(v_toCold_3505_, 11);
v_hasTrace_3508_ = lean_ctor_get_uint8(v_options_3506_, sizeof(void*)*1);
v___f_3509_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__0));
if (v_hasTrace_3508_ == 0)
{
lean_object* v___x_3510_; 
v___x_3510_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3492_, v___f_3509_, v_a_3493_, v_a_3494_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_, v_a_3503_);
return v___x_3510_;
}
else
{
lean_object* v___f_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; uint8_t v___x_3515_; lean_object* v___y_3517_; lean_object* v___y_3518_; lean_object* v_a_3519_; lean_object* v___y_3532_; lean_object* v___y_3533_; lean_object* v_a_3534_; 
v___f_3511_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___closed__1));
v___x_3512_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__0));
v___x_3513_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_normalizeEprFact_spec__1___redArg___closed__0));
v___x_3514_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline___closed__1);
v___x_3515_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3507_, v_options_3506_, v___x_3514_);
if (v___x_3515_ == 0)
{
lean_object* v___x_3584_; uint8_t v___x_3585_; 
v___x_3584_ = l_Lean_trace_profiler;
v___x_3585_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_3506_, v___x_3584_);
if (v___x_3585_ == 0)
{
lean_object* v___x_3586_; 
v___x_3586_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3492_, v___f_3509_, v_a_3493_, v_a_3494_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_, v_a_3503_);
return v___x_3586_;
}
else
{
goto v___jp_3543_;
}
}
else
{
goto v___jp_3543_;
}
v___jp_3516_:
{
lean_object* v___x_3520_; double v___x_3521_; double v___x_3522_; double v___x_3523_; double v___x_3524_; double v___x_3525_; lean_object* v___x_3526_; lean_object* v___x_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; 
v___x_3520_ = lean_io_mono_nanos_now();
v___x_3521_ = lean_float_of_nat(v___y_3518_);
lean_dec(v___y_3518_);
v___x_3522_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3523_ = lean_float_div(v___x_3521_, v___x_3522_);
v___x_3524_ = lean_float_of_nat(v___x_3520_);
lean_dec(v___x_3520_);
v___x_3525_ = lean_float_div(v___x_3524_, v___x_3522_);
v___x_3526_ = lean_box_float(v___x_3523_);
v___x_3527_ = lean_box_float(v___x_3525_);
v___x_3528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3528_, 0, v___x_3526_);
lean_ctor_set(v___x_3528_, 1, v___x_3527_);
v___x_3529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3529_, 0, v_a_3519_);
lean_ctor_set(v___x_3529_, 1, v___x_3528_);
v___x_3530_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___x_3512_, v_hasTrace_3508_, v___x_3513_, v_options_3506_, v___x_3515_, v___y_3517_, v___f_3511_, v___x_3529_, v_a_3493_, v_a_3494_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_, v_a_3503_);
return v___x_3530_;
}
v___jp_3531_:
{
lean_object* v___x_3535_; double v___x_3536_; double v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; 
v___x_3535_ = lean_io_get_num_heartbeats();
v___x_3536_ = lean_float_of_nat(v___y_3533_);
lean_dec(v___y_3533_);
v___x_3537_ = lean_float_of_nat(v___x_3535_);
lean_dec(v___x_3535_);
v___x_3538_ = lean_box_float(v___x_3536_);
v___x_3539_ = lean_box_float(v___x_3537_);
v___x_3540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3540_, 0, v___x_3538_);
lean_ctor_set(v___x_3540_, 1, v___x_3539_);
v___x_3541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3541_, 0, v_a_3534_);
lean_ctor_set(v___x_3541_, 1, v___x_3540_);
v___x_3542_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_0__Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize_runPipeline_spec__0(v___x_3512_, v_hasTrace_3508_, v___x_3513_, v_options_3506_, v___x_3515_, v___y_3532_, v___f_3511_, v___x_3541_, v_a_3493_, v_a_3494_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_, v_a_3503_);
return v___x_3542_;
}
v___jp_3543_:
{
lean_object* v___x_3544_; lean_object* v_a_3545_; lean_object* v___x_3546_; uint8_t v___x_3547_; 
v___x_3544_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__1___redArg(v_a_3503_);
v_a_3545_ = lean_ctor_get(v___x_3544_, 0);
lean_inc(v_a_3545_);
lean_dec_ref(v___x_3544_);
v___x_3546_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3547_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_normalizeEprQuantifiers_spec__2(v_options_3506_, v___x_3546_);
if (v___x_3547_ == 0)
{
lean_object* v___x_3548_; lean_object* v___x_3549_; 
v___x_3548_ = lean_io_mono_nanos_now();
v___x_3549_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3492_, v___f_3509_, v_a_3493_, v_a_3494_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_, v_a_3503_);
if (lean_ptr_tag(v___x_3549_) == 0)
{
lean_object* v_a_3550_; lean_object* v___x_3552_; uint8_t v_isShared_3553_; uint8_t v_isSharedCheck_3557_; 
v_a_3550_ = lean_ctor_get(v___x_3549_, 0);
v_isSharedCheck_3557_ = !lean_is_exclusive(v___x_3549_);
if (v_isSharedCheck_3557_ == 0)
{
v___x_3552_ = v___x_3549_;
v_isShared_3553_ = v_isSharedCheck_3557_;
goto v_resetjp_3551_;
}
else
{
lean_inc(v_a_3550_);
lean_dec(v___x_3549_);
v___x_3552_ = lean_box(0);
v_isShared_3553_ = v_isSharedCheck_3557_;
goto v_resetjp_3551_;
}
v_resetjp_3551_:
{
lean_object* v___x_3555_; 
if (v_isShared_3553_ == 0)
{
lean_ctor_set_tag(v___x_3552_, 1);
v___x_3555_ = v___x_3552_;
goto v_reusejp_3554_;
}
else
{
lean_object* v_reuseFailAlloc_3556_; 
v_reuseFailAlloc_3556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3556_, 0, v_a_3550_);
v___x_3555_ = v_reuseFailAlloc_3556_;
goto v_reusejp_3554_;
}
v_reusejp_3554_:
{
v___y_3517_ = v_a_3545_;
v___y_3518_ = v___x_3548_;
v_a_3519_ = v___x_3555_;
goto v___jp_3516_;
}
}
}
else
{
lean_object* v_a_3558_; lean_object* v___x_3560_; uint8_t v_isShared_3561_; uint8_t v_isSharedCheck_3565_; 
v_a_3558_ = lean_ctor_get(v___x_3549_, 0);
v_isSharedCheck_3565_ = !lean_is_exclusive(v___x_3549_);
if (v_isSharedCheck_3565_ == 0)
{
v___x_3560_ = v___x_3549_;
v_isShared_3561_ = v_isSharedCheck_3565_;
goto v_resetjp_3559_;
}
else
{
lean_inc(v_a_3558_);
lean_dec(v___x_3549_);
v___x_3560_ = lean_box(0);
v_isShared_3561_ = v_isSharedCheck_3565_;
goto v_resetjp_3559_;
}
v_resetjp_3559_:
{
lean_object* v___x_3563_; 
if (v_isShared_3561_ == 0)
{
lean_ctor_set_tag(v___x_3560_, 0);
v___x_3563_ = v___x_3560_;
goto v_reusejp_3562_;
}
else
{
lean_object* v_reuseFailAlloc_3564_; 
v_reuseFailAlloc_3564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3564_, 0, v_a_3558_);
v___x_3563_ = v_reuseFailAlloc_3564_;
goto v_reusejp_3562_;
}
v_reusejp_3562_:
{
v___y_3517_ = v_a_3545_;
v___y_3518_ = v___x_3548_;
v_a_3519_ = v___x_3563_;
goto v___jp_3516_;
}
}
}
}
else
{
lean_object* v___x_3566_; lean_object* v___x_3567_; 
v___x_3566_ = lean_io_get_num_heartbeats();
v___x_3567_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___lam__1(v_hyps_x3f_3492_, v___f_3509_, v_a_3493_, v_a_3494_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_, v_a_3503_);
if (lean_ptr_tag(v___x_3567_) == 0)
{
lean_object* v_a_3568_; lean_object* v___x_3570_; uint8_t v_isShared_3571_; uint8_t v_isSharedCheck_3575_; 
v_a_3568_ = lean_ctor_get(v___x_3567_, 0);
v_isSharedCheck_3575_ = !lean_is_exclusive(v___x_3567_);
if (v_isSharedCheck_3575_ == 0)
{
v___x_3570_ = v___x_3567_;
v_isShared_3571_ = v_isSharedCheck_3575_;
goto v_resetjp_3569_;
}
else
{
lean_inc(v_a_3568_);
lean_dec(v___x_3567_);
v___x_3570_ = lean_box(0);
v_isShared_3571_ = v_isSharedCheck_3575_;
goto v_resetjp_3569_;
}
v_resetjp_3569_:
{
lean_object* v___x_3573_; 
if (v_isShared_3571_ == 0)
{
lean_ctor_set_tag(v___x_3570_, 1);
v___x_3573_ = v___x_3570_;
goto v_reusejp_3572_;
}
else
{
lean_object* v_reuseFailAlloc_3574_; 
v_reuseFailAlloc_3574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3574_, 0, v_a_3568_);
v___x_3573_ = v_reuseFailAlloc_3574_;
goto v_reusejp_3572_;
}
v_reusejp_3572_:
{
v___y_3532_ = v_a_3545_;
v___y_3533_ = v___x_3566_;
v_a_3534_ = v___x_3573_;
goto v___jp_3531_;
}
}
}
else
{
lean_object* v_a_3576_; lean_object* v___x_3578_; uint8_t v_isShared_3579_; uint8_t v_isSharedCheck_3583_; 
v_a_3576_ = lean_ctor_get(v___x_3567_, 0);
v_isSharedCheck_3583_ = !lean_is_exclusive(v___x_3567_);
if (v_isSharedCheck_3583_ == 0)
{
v___x_3578_ = v___x_3567_;
v_isShared_3579_ = v_isSharedCheck_3583_;
goto v_resetjp_3577_;
}
else
{
lean_inc(v_a_3576_);
lean_dec(v___x_3567_);
v___x_3578_ = lean_box(0);
v_isShared_3579_ = v_isSharedCheck_3583_;
goto v_resetjp_3577_;
}
v_resetjp_3577_:
{
lean_object* v___x_3581_; 
if (v_isShared_3579_ == 0)
{
lean_ctor_set_tag(v___x_3578_, 0);
v___x_3581_ = v___x_3578_;
goto v_reusejp_3580_;
}
else
{
lean_object* v_reuseFailAlloc_3582_; 
v_reuseFailAlloc_3582_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3582_, 0, v_a_3576_);
v___x_3581_ = v_reuseFailAlloc_3582_;
goto v_reusejp_3580_;
}
v_reusejp_3580_:
{
v___y_3532_ = v_a_3545_;
v___y_3533_ = v___x_3566_;
v_a_3534_ = v___x_3581_;
goto v___jp_3531_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize___boxed(lean_object* v_hyps_x3f_3587_, lean_object* v_a_3588_, lean_object* v_a_3589_, lean_object* v_a_3590_, lean_object* v_a_3591_, lean_object* v_a_3592_, lean_object* v_a_3593_, lean_object* v_a_3594_, lean_object* v_a_3595_, lean_object* v_a_3596_, lean_object* v_a_3597_, lean_object* v_a_3598_, lean_object* v_a_3599_){
_start:
{
lean_object* v_res_3600_; 
v_res_3600_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(v_hyps_x3f_3587_, v_a_3588_, v_a_3589_, v_a_3590_, v_a_3591_, v_a_3592_, v_a_3593_, v_a_3594_, v_a_3595_, v_a_3596_, v_a_3597_, v_a_3598_);
lean_dec(v_a_3598_);
lean_dec_ref(v_a_3597_);
lean_dec(v_a_3596_);
lean_dec_ref(v_a_3595_);
lean_dec(v_a_3594_);
lean_dec_ref(v_a_3593_);
lean_dec(v_a_3592_);
lean_dec_ref(v_a_3591_);
lean_dec(v_a_3590_);
lean_dec(v_a_3589_);
lean_dec_ref(v_a_3588_);
lean_dec(v_hyps_x3f_3587_);
return v_res_3600_;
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
