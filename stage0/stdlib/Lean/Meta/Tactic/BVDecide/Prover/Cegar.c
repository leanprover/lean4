// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.Prover.Cegar
// Imports: public import Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic public import Lean.Meta.Tactic.BVDecide.Prover.Cegar.BitVec public import Lean.Meta.Tactic.BVDecide.Prover.Cegar.Function public import Lean.Meta.Tactic.BVDecide.Prover.Cegar.Epr public import Lean.Meta.Tactic.BVDecide.Prover.Cegar.Lemmas public import Lean.Meta.Tactic.BVDecide.Prover.Cegar.Subsolver import Lean.Meta.Tactic.BVDecide.Prover.Bitblast import Lean.Meta.Tactic.BVDecide.External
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
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver___redArg(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_External_SatOptions_ofMode(uint8_t);
lean_object* l_Lean_Meta_Tactic_BVDecide_External_SatOptions_addIncremental(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_External_SatOptions_configureSolver(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec_decEq(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_checkUf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_checkEpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Elab_Tactic_BVDecide_BVDecideConfig_needsIncremental(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_CegarCert_ofLratCert(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_lratBitblaster___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_UnsatProver_map___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_BitVec_repr(lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_mono_nanos_now();
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
lean_object* lean_io_get_num_heartbeats();
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_checkBitVec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "bv_decide"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 94, .m_capacity = 94, .m_length = 93, .m_data = "bv_decide reached its round limit, consider increasing it via the `cegarRounds` config option"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTheories(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTheories___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations_spec__0___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__3___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Model found"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__6___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4___boxed(lean_object**);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "bv"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__3_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__3_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(139, 41, 106, 94, 234, 34, 111, 146)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__5_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__6;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " = "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__7_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__8;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___boxed(lean_object**);
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___lam__0___boxed, .m_arity = 16, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__5___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "CEGAR step"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0___closed__1_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__1___boxed(lean_object**);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__1_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__1___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "The countermodel stayed the same for two iterations, this is a bug."};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__1;
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0___boxed, .m_arity = 16, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_configureSolver___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_configureSolver___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_configureSolver(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_configureSolver___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__0___boxed(lean_object**);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_cegarBlaster___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_CegarCert_ofLratCert, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_cegarBlaster___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_cegarBlaster___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_cegarBlaster(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_cegarBlaster___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0_spec__0(lean_object* v_msgData_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_){
_start:
{
lean_object* v___x_7_; lean_object* v_env_8_; uint8_t v___x_9_; lean_object* v_env_10_; lean_object* v___x_11_; lean_object* v_toCold_12_; lean_object* v_mctx_13_; lean_object* v_lctx_14_; lean_object* v_options_15_; lean_object* v___x_16_; lean_object* v___x_17_; uint8_t v_tag_18_; 
v___x_7_ = lean_st_ref_get(v___y_5_);
v_env_8_ = lean_ctor_get(v___x_7_, 0);
lean_inc_ref(v_env_8_);
lean_dec(v___x_7_);
v___x_9_ = 0;
v_env_10_ = l_Lean_Environment_setRecordingDeps(v_env_8_, v___x_9_);
v___x_11_ = lean_st_ref_get(v___y_3_);
v_toCold_12_ = lean_ctor_get(v___y_4_, 0);
v_mctx_13_ = lean_ctor_get(v___x_11_, 0);
lean_inc_ref(v_mctx_13_);
lean_dec(v___x_11_);
v_lctx_14_ = lean_ctor_get(v___y_2_, 2);
v_options_15_ = lean_ctor_get(v_toCold_12_, 2);
lean_inc_ref(v_options_15_);
lean_inc_ref(v_lctx_14_);
v___x_16_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_16_, 0, v_env_10_);
lean_ctor_set(v___x_16_, 1, v_mctx_13_);
lean_ctor_set(v___x_16_, 2, v_lctx_14_);
lean_ctor_set(v___x_16_, 3, v_options_15_);
v___x_17_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_17_, 0, v___x_16_);
lean_ctor_set(v___x_17_, 1, v_msgData_1_);
v_tag_18_ = 0;
struct lean_results_1 _res = {v___x_17_, v_tag_18_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0_spec__0___boxed(lean_object* v_msgData_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v_res_25_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0_spec__0(v_msgData_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_);
v_res_25_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_25_, 0, _res.v0);
}
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
return v_res_25_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0___redArg(lean_object* v_msg_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v_ref_32_; lean_object* v___y_33_; uint8_t v___y_34_; lean_object* v___x_35_; uint8_t v_tag_36_; 
v_ref_32_ = lean_ctor_get(v___y_29_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0_spec__0(v_msg_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
v___y_33_ = _res.v0;
v___y_34_ = _res.v1;
}
lean_inc(v_ref_32_);
v___x_35_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_35_, 0, v_ref_32_);
lean_ctor_set(v___x_35_, 1, v___y_33_);
v_tag_36_ = 1;
struct lean_results_1 _res = {v___x_35_, v_tag_36_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0___redArg___boxed(lean_object* v_msg_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_res_43_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0___redArg(v_msg_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
v_res_43_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_43_, 0, _res.v0);
}
lean_dec(v___y_41_);
lean_dec_ref(v___y_40_);
lean_dec(v___y_39_);
lean_dec_ref(v___y_38_);
return v_res_43_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination___closed__2(void){
_start:
{
lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_46_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination___closed__1));
v___x_47_ = l_Lean_stringToMessageData(v___x_46_);
return v___x_47_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination(lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_){
_start:
{
lean_object* v___y_64_; lean_object* v___x_85_; lean_object* v___y_86_; uint8_t v___y_87_; 
v___x_85_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination___closed__0));
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_85_, v_a_60_, v_a_61_);
v___y_86_ = _res.v0;
v___y_87_ = _res.v1;
}
if (v___y_87_ == 0)
{
lean_object* v___x_88_; lean_object* v_roundBudget_89_; lean_object* v___x_90_; uint8_t v___x_91_; 
lean_dec(v___y_86_);
v___x_88_ = lean_st_ref_get(v_a_49_);
v_roundBudget_89_ = lean_ctor_get(v___x_88_, 5);
lean_inc(v_roundBudget_89_);
lean_dec(v___x_88_);
v___x_90_ = lean_unsigned_to_nat(0u);
v___x_91_ = lean_nat_dec_eq(v_roundBudget_89_, v___x_90_);
lean_dec(v_roundBudget_89_);
if (v___x_91_ == 0)
{
v___y_64_ = v_a_49_;
goto v___jp_63_;
}
else
{
lean_object* v___x_92_; 
v___x_92_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination___closed__2);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0___redArg(v___x_92_, v_a_58_, v_a_59_, v_a_60_, v_a_61_);
}
}
else
{
struct lean_results_1 _res = {v___y_86_, v___y_87_};
return _res;
}
v___jp_63_:
{
lean_object* v___x_65_; lean_object* v_satExpr_66_; lean_object* v_hypQueue_67_; lean_object* v_usedHyps_68_; uint8_t v_didChange_69_; lean_object* v_theoryState_70_; lean_object* v_solverTimeBudgetMs_71_; lean_object* v_roundBudget_72_; lean_object* v___x_74_; uint8_t v_isShared_75_; uint8_t v_isSharedCheck_84_; 
v___x_65_ = lean_st_ref_take(v___y_64_);
v_satExpr_66_ = lean_ctor_get(v___x_65_, 0);
v_hypQueue_67_ = lean_ctor_get(v___x_65_, 1);
v_usedHyps_68_ = lean_ctor_get(v___x_65_, 2);
v_didChange_69_ = lean_ctor_get_uint8(v___x_65_, sizeof(void*)*6);
v_theoryState_70_ = lean_ctor_get(v___x_65_, 3);
v_solverTimeBudgetMs_71_ = lean_ctor_get(v___x_65_, 4);
v_roundBudget_72_ = lean_ctor_get(v___x_65_, 5);
v_isSharedCheck_84_ = !lean_is_exclusive(v___x_65_);
if (v_isSharedCheck_84_ == 0)
{
v___x_74_ = v___x_65_;
v_isShared_75_ = v_isSharedCheck_84_;
goto v_resetjp_73_;
}
else
{
lean_inc(v_roundBudget_72_);
lean_inc(v_solverTimeBudgetMs_71_);
lean_inc(v_theoryState_70_);
lean_inc(v_usedHyps_68_);
lean_inc(v_hypQueue_67_);
lean_inc(v_satExpr_66_);
lean_dec(v___x_65_);
v___x_74_ = lean_box(0);
v_isShared_75_ = v_isSharedCheck_84_;
goto v_resetjp_73_;
}
v_resetjp_73_:
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_80_; 
v___x_76_ = lean_box(0);
v___x_77_ = lean_unsigned_to_nat(1u);
v___x_78_ = lean_nat_sub(v_roundBudget_72_, v___x_77_);
lean_dec(v_roundBudget_72_);
if (v_isShared_75_ == 0)
{
lean_ctor_set(v___x_74_, 5, v___x_78_);
v___x_80_ = v___x_74_;
goto v_reusejp_79_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v_satExpr_66_);
lean_ctor_set(v_reuseFailAlloc_83_, 1, v_hypQueue_67_);
lean_ctor_set(v_reuseFailAlloc_83_, 2, v_usedHyps_68_);
lean_ctor_set(v_reuseFailAlloc_83_, 3, v_theoryState_70_);
lean_ctor_set(v_reuseFailAlloc_83_, 4, v_solverTimeBudgetMs_71_);
lean_ctor_set(v_reuseFailAlloc_83_, 5, v___x_78_);
lean_ctor_set_uint8(v_reuseFailAlloc_83_, sizeof(void*)*6, v_didChange_69_);
v___x_80_ = v_reuseFailAlloc_83_;
goto v_reusejp_79_;
}
v_reusejp_79_:
{
lean_object* v___x_81_; uint8_t v_tag_82_; 
v___x_81_ = lean_st_ref_put(v___y_64_, v___x_80_);
v_tag_82_ = 0;
struct lean_results_1 _res = {v___x_76_, v_tag_82_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination___boxed(lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_){
_start:
{
lean_object* v_res_110_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination(v_a_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_, v_a_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_);
v_res_110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_110_, 0, _res.v0);
}
lean_dec(v_a_108_);
lean_dec_ref(v_a_107_);
lean_dec(v_a_106_);
lean_dec_ref(v_a_105_);
lean_dec(v_a_104_);
lean_dec_ref(v_a_103_);
lean_dec(v_a_102_);
lean_dec_ref(v_a_101_);
lean_dec(v_a_100_);
lean_dec(v_a_99_);
lean_dec_ref(v_a_98_);
lean_dec(v_a_97_);
lean_dec(v_a_96_);
lean_dec_ref(v_a_95_);
return v_res_110_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0(lean_object* v_00_u03b1_111_, lean_object* v_msg_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0___redArg(v_msg_112_, v___y_123_, v___y_124_, v___y_125_, v___y_126_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03b1_130_ = _args[0];
lean_object* v_msg_131_ = _args[1];
lean_object* v___y_132_ = _args[2];
lean_object* v___y_133_ = _args[3];
lean_object* v___y_134_ = _args[4];
lean_object* v___y_135_ = _args[5];
lean_object* v___y_136_ = _args[6];
lean_object* v___y_137_ = _args[7];
lean_object* v___y_138_ = _args[8];
lean_object* v___y_139_ = _args[9];
lean_object* v___y_140_ = _args[10];
lean_object* v___y_141_ = _args[11];
lean_object* v___y_142_ = _args[12];
lean_object* v___y_143_ = _args[13];
lean_object* v___y_144_ = _args[14];
lean_object* v___y_145_ = _args[15];
lean_object* v___y_146_ = _args[16];
_start:
{
lean_object* v_res_147_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0(v_00_u03b1_130_, v_msg_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_, v___y_139_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_, v___y_145_);
v_res_147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_147_, 0, _res.v0);
}
lean_dec(v___y_145_);
lean_dec_ref(v___y_144_);
lean_dec(v___y_143_);
lean_dec_ref(v___y_142_);
lean_dec(v___y_141_);
lean_dec_ref(v___y_140_);
lean_dec(v___y_139_);
lean_dec_ref(v___y_138_);
lean_dec(v___y_137_);
lean_dec(v___y_136_);
lean_dec_ref(v___y_135_);
lean_dec(v___y_134_);
lean_dec(v___y_133_);
lean_dec_ref(v___y_132_);
return v_res_147_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTheories(lean_object* v_cex_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_){
_start:
{
lean_object* v___y_164_; uint8_t v___y_165_; 
lean_inc_ref(v_cex_148_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_checkUf(v_cex_148_, v_a_149_, v_a_150_, v_a_151_, v_a_152_, v_a_153_, v_a_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_);
v___y_164_ = _res.v0;
v___y_165_ = _res.v1;
}
if (v___y_165_ == 0)
{
uint8_t v___x_166_; 
v___x_166_ = lean_unbox(v___y_164_);
lean_dec(v___y_164_);
if (v___x_166_ == 0)
{
lean_object* v___y_167_; uint8_t v___y_168_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_checkEpr(v_cex_148_, v_a_149_, v_a_150_, v_a_151_, v_a_152_, v_a_153_, v_a_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_);
v___y_167_ = _res.v0;
v___y_168_ = _res.v1;
}
if (v___y_168_ == 0)
{
lean_object* v___x_169_; uint8_t v_tag_170_; 
lean_dec(v___y_167_);
v___x_169_ = lean_box(0);
v_tag_170_ = 0;
struct lean_results_1 _res = {v___x_169_, v_tag_170_};
return _res;
}
else
{
uint8_t v_tag_171_; 
v_tag_171_ = 1;
struct lean_results_1 _res = {v___y_167_, v_tag_171_};
return _res;
}
}
else
{
lean_object* v___x_172_; uint8_t v_tag_173_; 
lean_dec_ref(v_cex_148_);
v___x_172_ = lean_box(0);
v_tag_173_ = 0;
struct lean_results_1 _res = {v___x_172_, v_tag_173_};
return _res;
}
}
else
{
uint8_t v_tag_174_; 
lean_dec_ref(v_cex_148_);
v_tag_174_ = 1;
struct lean_results_1 _res = {v___y_164_, v_tag_174_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTheories___boxed(lean_object* v_cex_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_){
_start:
{
lean_object* v_res_191_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTheories(v_cex_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_, v_a_180_, v_a_181_, v_a_182_, v_a_183_, v_a_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_, v_a_189_);
v_res_191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_191_, 0, _res.v0);
}
lean_dec(v_a_189_);
lean_dec_ref(v_a_188_);
lean_dec(v_a_187_);
lean_dec_ref(v_a_186_);
lean_dec(v_a_185_);
lean_dec_ref(v_a_184_);
lean_dec(v_a_183_);
lean_dec_ref(v_a_182_);
lean_dec(v_a_181_);
lean_dec(v_a_180_);
lean_dec_ref(v_a_179_);
lean_dec(v_a_178_);
lean_dec(v_a_177_);
lean_dec_ref(v_a_176_);
return v_res_191_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations_spec__0_spec__0(lean_object* v_as_192_, size_t v_i_193_, size_t v_stop_194_, lean_object* v_b_195_){
_start:
{
lean_object* v___y_197_; uint8_t v___x_201_; 
v___x_201_ = lean_usize_dec_eq(v_i_193_, v_stop_194_);
if (v___x_201_ == 0)
{
lean_object* v___x_202_; lean_object* v_snd_203_; lean_object* v_fst_204_; uint8_t v___x_205_; 
v___x_202_ = lean_array_uget_borrowed(v_as_192_, v_i_193_);
v_snd_203_ = lean_ctor_get(v___x_202_, 1);
lean_inc(v_snd_203_);
v_fst_204_ = lean_ctor_get(v_snd_203_, 0);
v___x_205_ = lean_unbox(v_fst_204_);
if (v___x_205_ == 0)
{
lean_object* v_fst_206_; lean_object* v_snd_207_; lean_object* v___x_209_; uint8_t v_isShared_210_; uint8_t v_isSharedCheck_215_; 
v_fst_206_ = lean_ctor_get(v___x_202_, 0);
v_snd_207_ = lean_ctor_get(v_snd_203_, 1);
v_isSharedCheck_215_ = !lean_is_exclusive(v_snd_203_);
if (v_isSharedCheck_215_ == 0)
{
lean_object* v_unused_216_; 
v_unused_216_ = lean_ctor_get(v_snd_203_, 0);
lean_dec(v_unused_216_);
v___x_209_ = v_snd_203_;
v_isShared_210_ = v_isSharedCheck_215_;
goto v_resetjp_208_;
}
else
{
lean_inc(v_snd_207_);
lean_dec(v_snd_203_);
v___x_209_ = lean_box(0);
v_isShared_210_ = v_isSharedCheck_215_;
goto v_resetjp_208_;
}
v_resetjp_208_:
{
lean_object* v___x_212_; 
lean_inc(v_fst_206_);
if (v_isShared_210_ == 0)
{
lean_ctor_set(v___x_209_, 0, v_fst_206_);
v___x_212_ = v___x_209_;
goto v_reusejp_211_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v_fst_206_);
lean_ctor_set(v_reuseFailAlloc_214_, 1, v_snd_207_);
v___x_212_ = v_reuseFailAlloc_214_;
goto v_reusejp_211_;
}
v_reusejp_211_:
{
lean_object* v___x_213_; 
v___x_213_ = lean_array_push(v_b_195_, v___x_212_);
v___y_197_ = v___x_213_;
goto v___jp_196_;
}
}
}
else
{
lean_dec(v_snd_203_);
v___y_197_ = v_b_195_;
goto v___jp_196_;
}
}
else
{
return v_b_195_;
}
v___jp_196_:
{
size_t v___x_198_; size_t v___x_199_; 
v___x_198_ = ((size_t)1ULL);
v___x_199_ = lean_usize_add(v_i_193_, v___x_198_);
v_i_193_ = v___x_199_;
v_b_195_ = v___y_197_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations_spec__0_spec__0___boxed(lean_object* v_as_217_, lean_object* v_i_218_, lean_object* v_stop_219_, lean_object* v_b_220_){
_start:
{
size_t v_i_boxed_221_; size_t v_stop_boxed_222_; lean_object* v_res_223_; 
v_i_boxed_221_ = lean_unbox_usize(v_i_218_);
lean_dec(v_i_218_);
v_stop_boxed_222_ = lean_unbox_usize(v_stop_219_);
lean_dec(v_stop_219_);
v_res_223_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations_spec__0_spec__0(v_as_217_, v_i_boxed_221_, v_stop_boxed_222_, v_b_220_);
lean_dec_ref(v_as_217_);
return v_res_223_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations_spec__0(lean_object* v_as_226_, lean_object* v_start_227_, lean_object* v_stop_228_){
_start:
{
lean_object* v___x_229_; uint8_t v___x_230_; 
v___x_229_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations_spec__0___closed__0));
v___x_230_ = lean_nat_dec_lt(v_start_227_, v_stop_228_);
if (v___x_230_ == 0)
{
return v___x_229_;
}
else
{
lean_object* v___x_231_; uint8_t v___x_232_; 
v___x_231_ = lean_array_get_size(v_as_226_);
v___x_232_ = lean_nat_dec_le(v_stop_228_, v___x_231_);
if (v___x_232_ == 0)
{
uint8_t v___x_233_; 
v___x_233_ = lean_nat_dec_lt(v_start_227_, v___x_231_);
if (v___x_233_ == 0)
{
return v___x_229_;
}
else
{
size_t v___x_234_; size_t v___x_235_; lean_object* v___x_236_; 
v___x_234_ = lean_usize_of_nat(v_start_227_);
v___x_235_ = lean_usize_of_nat(v___x_231_);
v___x_236_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations_spec__0_spec__0(v_as_226_, v___x_234_, v___x_235_, v___x_229_);
return v___x_236_;
}
}
else
{
size_t v___x_237_; size_t v___x_238_; lean_object* v___x_239_; 
v___x_237_ = lean_usize_of_nat(v_start_227_);
v___x_238_ = lean_usize_of_nat(v_stop_228_);
v___x_239_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations_spec__0_spec__0(v_as_226_, v___x_237_, v___x_238_, v___x_229_);
return v___x_239_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations_spec__0___boxed(lean_object* v_as_240_, lean_object* v_start_241_, lean_object* v_stop_242_){
_start:
{
lean_object* v_res_243_; 
v_res_243_ = l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations_spec__0(v_as_240_, v_start_241_, v_stop_242_);
lean_dec(v_stop_242_);
lean_dec(v_start_241_);
lean_dec_ref(v_as_240_);
return v_res_243_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations___redArg(lean_object* v_cex_244_){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; uint8_t v_tag_249_; 
v___x_246_ = lean_unsigned_to_nat(0u);
v___x_247_ = lean_array_get_size(v_cex_244_);
v___x_248_ = l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations_spec__0(v_cex_244_, v___x_246_, v___x_247_);
v_tag_249_ = 0;
struct lean_results_1 _res = {v___x_248_, v_tag_249_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations___redArg___boxed(lean_object* v_cex_250_, lean_object* v_a_251_){
_start:
{
lean_object* v_res_252_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations___redArg(v_cex_250_);
v_res_252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_252_, 0, _res.v0);
}
lean_dec_ref(v_cex_250_);
return v_res_252_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations(lean_object* v_cex_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_){
_start:
{
return l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations___redArg(v_cex_253_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations___boxed(lean_object* v_cex_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_){
_start:
{
lean_object* v_res_287_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations(v_cex_271_, v_a_272_, v_a_273_, v_a_274_, v_a_275_, v_a_276_, v_a_277_, v_a_278_, v_a_279_, v_a_280_, v_a_281_, v_a_282_, v_a_283_, v_a_284_, v_a_285_);
v_res_287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_287_, 0, _res.v0);
}
lean_dec(v_a_285_);
lean_dec_ref(v_a_284_);
lean_dec(v_a_283_);
lean_dec_ref(v_a_282_);
lean_dec(v_a_281_);
lean_dec_ref(v_a_280_);
lean_dec(v_a_279_);
lean_dec_ref(v_a_278_);
lean_dec(v_a_277_);
lean_dec(v_a_276_);
lean_dec_ref(v_a_275_);
lean_dec(v_a_274_);
lean_dec(v_a_273_);
lean_dec_ref(v_a_272_);
lean_dec_ref(v_cex_271_);
return v_res_287_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
v___x_288_ = lean_unsigned_to_nat(32u);
v___x_289_ = lean_mk_empty_array_with_capacity(v___x_288_);
v___x_290_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_290_, 0, v___x_289_);
return v___x_290_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg___closed__1(void){
_start:
{
size_t v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; 
v___x_291_ = ((size_t)5ULL);
v___x_292_ = lean_unsigned_to_nat(0u);
v___x_293_ = lean_unsigned_to_nat(32u);
v___x_294_ = lean_mk_empty_array_with_capacity(v___x_293_);
v___x_295_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg___closed__0);
v___x_296_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_296_, 0, v___x_295_);
lean_ctor_set(v___x_296_, 1, v___x_294_);
lean_ctor_set(v___x_296_, 2, v___x_292_);
lean_ctor_set(v___x_296_, 3, v___x_292_);
lean_ctor_set_usize(v___x_296_, 4, v___x_291_);
return v___x_296_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg(lean_object* v___y_297_){
_start:
{
lean_object* v___x_299_; lean_object* v_traceState_300_; lean_object* v_traces_301_; lean_object* v___x_302_; lean_object* v_traceState_303_; lean_object* v_env_304_; lean_object* v_nextMacroScope_305_; lean_object* v_ngen_306_; lean_object* v_auxDeclNGen_307_; lean_object* v_cache_308_; lean_object* v_recordedDeps_309_; lean_object* v_messages_310_; lean_object* v_infoState_311_; lean_object* v_snapshotTasks_312_; lean_object* v___x_314_; uint8_t v_isShared_315_; uint8_t v_isSharedCheck_331_; 
v___x_299_ = lean_st_ref_get(v___y_297_);
v_traceState_300_ = lean_ctor_get(v___x_299_, 4);
lean_inc_ref(v_traceState_300_);
lean_dec(v___x_299_);
v_traces_301_ = lean_ctor_get(v_traceState_300_, 0);
lean_inc_ref(v_traces_301_);
lean_dec_ref(v_traceState_300_);
v___x_302_ = lean_st_ref_take(v___y_297_);
v_traceState_303_ = lean_ctor_get(v___x_302_, 4);
v_env_304_ = lean_ctor_get(v___x_302_, 0);
v_nextMacroScope_305_ = lean_ctor_get(v___x_302_, 1);
v_ngen_306_ = lean_ctor_get(v___x_302_, 2);
v_auxDeclNGen_307_ = lean_ctor_get(v___x_302_, 3);
v_cache_308_ = lean_ctor_get(v___x_302_, 5);
v_recordedDeps_309_ = lean_ctor_get(v___x_302_, 6);
v_messages_310_ = lean_ctor_get(v___x_302_, 7);
v_infoState_311_ = lean_ctor_get(v___x_302_, 8);
v_snapshotTasks_312_ = lean_ctor_get(v___x_302_, 9);
v_isSharedCheck_331_ = !lean_is_exclusive(v___x_302_);
if (v_isSharedCheck_331_ == 0)
{
v___x_314_ = v___x_302_;
v_isShared_315_ = v_isSharedCheck_331_;
goto v_resetjp_313_;
}
else
{
lean_inc(v_snapshotTasks_312_);
lean_inc(v_infoState_311_);
lean_inc(v_messages_310_);
lean_inc(v_recordedDeps_309_);
lean_inc(v_cache_308_);
lean_inc(v_traceState_303_);
lean_inc(v_auxDeclNGen_307_);
lean_inc(v_ngen_306_);
lean_inc(v_nextMacroScope_305_);
lean_inc(v_env_304_);
lean_dec(v___x_302_);
v___x_314_ = lean_box(0);
v_isShared_315_ = v_isSharedCheck_331_;
goto v_resetjp_313_;
}
v_resetjp_313_:
{
uint64_t v_tid_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_329_; 
v_tid_316_ = lean_ctor_get_uint64(v_traceState_303_, sizeof(void*)*1);
v_isSharedCheck_329_ = !lean_is_exclusive(v_traceState_303_);
if (v_isSharedCheck_329_ == 0)
{
lean_object* v_unused_330_; 
v_unused_330_ = lean_ctor_get(v_traceState_303_, 0);
lean_dec(v_unused_330_);
v___x_318_ = v_traceState_303_;
v_isShared_319_ = v_isSharedCheck_329_;
goto v_resetjp_317_;
}
else
{
lean_dec(v_traceState_303_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_329_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v___x_320_; lean_object* v___x_322_; 
v___x_320_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg___closed__1);
if (v_isShared_319_ == 0)
{
lean_ctor_set(v___x_318_, 0, v___x_320_);
v___x_322_ = v___x_318_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_328_; 
v_reuseFailAlloc_328_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_328_, 0, v___x_320_);
lean_ctor_set_uint64(v_reuseFailAlloc_328_, sizeof(void*)*1, v_tid_316_);
v___x_322_ = v_reuseFailAlloc_328_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
lean_object* v___x_324_; 
if (v_isShared_315_ == 0)
{
lean_ctor_set(v___x_314_, 4, v___x_322_);
v___x_324_ = v___x_314_;
goto v_reusejp_323_;
}
else
{
lean_object* v_reuseFailAlloc_327_; 
v_reuseFailAlloc_327_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_327_, 0, v_env_304_);
lean_ctor_set(v_reuseFailAlloc_327_, 1, v_nextMacroScope_305_);
lean_ctor_set(v_reuseFailAlloc_327_, 2, v_ngen_306_);
lean_ctor_set(v_reuseFailAlloc_327_, 3, v_auxDeclNGen_307_);
lean_ctor_set(v_reuseFailAlloc_327_, 4, v___x_322_);
lean_ctor_set(v_reuseFailAlloc_327_, 5, v_cache_308_);
lean_ctor_set(v_reuseFailAlloc_327_, 6, v_recordedDeps_309_);
lean_ctor_set(v_reuseFailAlloc_327_, 7, v_messages_310_);
lean_ctor_set(v_reuseFailAlloc_327_, 8, v_infoState_311_);
lean_ctor_set(v_reuseFailAlloc_327_, 9, v_snapshotTasks_312_);
v___x_324_ = v_reuseFailAlloc_327_;
goto v_reusejp_323_;
}
v_reusejp_323_:
{
lean_object* v___x_325_; uint8_t v_tag_326_; 
v___x_325_ = lean_st_ref_put(v___y_297_, v___x_324_);
v_tag_326_ = 0;
struct lean_results_1 _res = {v_traces_301_, v_tag_326_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg___boxed(lean_object* v___y_332_, lean_object* v___y_333_){
_start:
{
lean_object* v_res_334_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg(v___y_332_);
v_res_334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_334_, 0, _res.v0);
}
lean_dec(v___y_332_);
return v_res_334_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2(lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg(v___y_348_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___boxed(lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_){
_start:
{
lean_object* v_res_367_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2(v___y_352_, v___y_353_, v___y_354_, v___y_355_, v___y_356_, v___y_357_, v___y_358_, v___y_359_, v___y_360_, v___y_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_);
v_res_367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_367_, 0, _res.v0);
}
lean_dec(v___y_365_);
lean_dec_ref(v___y_364_);
lean_dec(v___y_363_);
lean_dec_ref(v___y_362_);
lean_dec(v___y_361_);
lean_dec_ref(v___y_360_);
lean_dec(v___y_359_);
lean_dec_ref(v___y_358_);
lean_dec(v___y_357_);
lean_dec(v___y_356_);
lean_dec_ref(v___y_355_);
lean_dec(v___y_354_);
lean_dec(v___y_353_);
lean_dec_ref(v___y_352_);
return v_res_367_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__3(lean_object* v_opts_368_, lean_object* v_opt_369_){
_start:
{
lean_object* v_name_370_; lean_object* v_defValue_371_; lean_object* v_map_372_; lean_object* v___x_373_; 
v_name_370_ = lean_ctor_get(v_opt_369_, 0);
v_defValue_371_ = lean_ctor_get(v_opt_369_, 1);
v_map_372_ = lean_ctor_get(v_opts_368_, 0);
v___x_373_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_372_, v_name_370_);
if (!lean_is_scalar(v___x_373_))
{
lean_object* v_val_375_; 
v_val_375_ = lean_ctor_get(v___x_373_, 0);
lean_inc(v_val_375_);
lean_dec_ref_known(v___x_373_, 1);
if (lean_obj_tag(v_val_375_) == 1)
{
uint8_t v_v_376_; 
v_v_376_ = lean_ctor_get_uint8(v_val_375_, 0);
lean_dec_ref_known(v_val_375_, 0);
return v_v_376_;
}
else
{
uint8_t v___x_377_; 
lean_dec(v_val_375_);
v___x_377_ = lean_unbox(v_defValue_371_);
return v___x_377_;
}
}
else
{
uint8_t v___x_374_; 
v___x_374_ = lean_unbox(v_defValue_371_);
return v___x_374_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__3___boxed(lean_object* v_opts_378_, lean_object* v_opt_379_){
_start:
{
uint8_t v_res_380_; lean_object* v_r_381_; 
v_res_380_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__3(v_opts_378_, v_opt_379_);
lean_dec_ref(v_opt_379_);
lean_dec_ref(v_opts_378_);
v_r_381_ = lean_box(v_res_380_);
return v_r_381_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___lam__0___closed__1(void){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; 
v___x_383_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___lam__0___closed__0));
v___x_384_ = l_Lean_stringToMessageData(v___x_383_);
return v___x_384_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___lam__0(lean_object* v_x_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_){
_start:
{
lean_object* v___x_401_; uint8_t v_tag_402_; 
v___x_401_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___lam__0___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___lam__0___closed__1);
v_tag_402_ = 0;
struct lean_results_1 _res = {v___x_401_, v_tag_402_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___lam__0___boxed(lean_object* v_x_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_){
_start:
{
lean_object* v_res_419_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___lam__0(v_x_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_, v___y_408_, v___y_409_, v___y_410_, v___y_411_, v___y_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_);
v_res_419_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_419_, 0, _res.v0);
}
lean_dec(v___y_417_);
lean_dec_ref(v___y_416_);
lean_dec(v___y_415_);
lean_dec_ref(v___y_414_);
lean_dec(v___y_413_);
lean_dec_ref(v___y_412_);
lean_dec(v___y_411_);
lean_dec_ref(v___y_410_);
lean_dec(v___y_409_);
lean_dec(v___y_408_);
lean_dec_ref(v___y_407_);
lean_dec(v___y_406_);
lean_dec(v___y_405_);
lean_dec_ref(v___y_404_);
lean_dec_ref(v_x_403_);
return v_res_419_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4_spec__5(size_t v_sz_420_, size_t v_i_421_, lean_object* v_bs_422_){
_start:
{
uint8_t v___x_423_; 
v___x_423_ = lean_usize_dec_lt(v_i_421_, v_sz_420_);
if (v___x_423_ == 0)
{
return v_bs_422_;
}
else
{
lean_object* v_v_424_; lean_object* v_msg_425_; lean_object* v___x_426_; lean_object* v_bs_x27_427_; size_t v___x_428_; size_t v___x_429_; lean_object* v___x_430_; 
v_v_424_ = lean_array_uget_borrowed(v_bs_422_, v_i_421_);
v_msg_425_ = lean_ctor_get(v_v_424_, 1);
lean_inc_ref(v_msg_425_);
v___x_426_ = lean_unsigned_to_nat(0u);
v_bs_x27_427_ = lean_array_uset(v_bs_422_, v_i_421_, v___x_426_);
v___x_428_ = ((size_t)1ULL);
v___x_429_ = lean_usize_add(v_i_421_, v___x_428_);
v___x_430_ = lean_array_uset(v_bs_x27_427_, v_i_421_, v_msg_425_);
v_i_421_ = v___x_429_;
v_bs_422_ = v___x_430_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4_spec__5___boxed(lean_object* v_sz_432_, lean_object* v_i_433_, lean_object* v_bs_434_){
_start:
{
size_t v_sz_boxed_435_; size_t v_i_boxed_436_; lean_object* v_res_437_; 
v_sz_boxed_435_ = lean_unbox_usize(v_sz_432_);
lean_dec(v_sz_432_);
v_i_boxed_436_ = lean_unbox_usize(v_i_433_);
lean_dec(v_i_433_);
v_res_437_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4_spec__5(v_sz_boxed_435_, v_i_boxed_436_, v_bs_434_);
return v_res_437_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4___redArg(lean_object* v_oldTraces_438_, lean_object* v_data_439_, lean_object* v_ref_440_, lean_object* v_msg_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_){
_start:
{
lean_object* v_toCold_447_; lean_object* v_currRecDepth_448_; lean_object* v_ref_449_; uint16_t v_optionFlags_450_; uint8_t v_suppressElabErrors_451_; uint8_t v_checkDeprecated_452_; uint8_t v_isRecordingDeps_453_; lean_object* v_ref_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v_traceState_457_; lean_object* v_traces_458_; lean_object* v___x_459_; size_t v_sz_460_; size_t v___x_461_; lean_object* v___x_462_; lean_object* v_msg_463_; lean_object* v___y_464_; uint8_t v___y_465_; lean_object* v___x_466_; lean_object* v_traceState_467_; lean_object* v_env_468_; lean_object* v_nextMacroScope_469_; lean_object* v_ngen_470_; lean_object* v_auxDeclNGen_471_; lean_object* v_cache_472_; lean_object* v_recordedDeps_473_; lean_object* v_messages_474_; lean_object* v_infoState_475_; lean_object* v_snapshotTasks_476_; lean_object* v___x_478_; uint8_t v_isShared_479_; uint8_t v_isSharedCheck_497_; 
v_toCold_447_ = lean_ctor_get(v___y_444_, 0);
v_currRecDepth_448_ = lean_ctor_get(v___y_444_, 1);
v_ref_449_ = lean_ctor_get(v___y_444_, 2);
v_optionFlags_450_ = lean_ctor_get_uint16(v___y_444_, sizeof(void*)*3);
v_suppressElabErrors_451_ = lean_ctor_get_uint8(v___y_444_, sizeof(void*)*3 + 2);
v_checkDeprecated_452_ = lean_ctor_get_uint8(v___y_444_, sizeof(void*)*3 + 3);
v_isRecordingDeps_453_ = lean_ctor_get_uint8(v___y_444_, sizeof(void*)*3 + 4);
v_ref_454_ = l_Lean_replaceRef(v_ref_440_, v_ref_449_);
lean_inc(v_currRecDepth_448_);
lean_inc_ref(v_toCold_447_);
v___x_455_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_455_, 0, v_toCold_447_);
lean_ctor_set(v___x_455_, 1, v_currRecDepth_448_);
lean_ctor_set(v___x_455_, 2, v_ref_454_);
lean_ctor_set_uint16(v___x_455_, sizeof(void*)*3, v_optionFlags_450_);
lean_ctor_set_uint8(v___x_455_, sizeof(void*)*3 + 2, v_suppressElabErrors_451_);
lean_ctor_set_uint8(v___x_455_, sizeof(void*)*3 + 3, v_checkDeprecated_452_);
lean_ctor_set_uint8(v___x_455_, sizeof(void*)*3 + 4, v_isRecordingDeps_453_);
v___x_456_ = lean_st_ref_get(v___y_445_);
v_traceState_457_ = lean_ctor_get(v___x_456_, 4);
lean_inc_ref(v_traceState_457_);
lean_dec(v___x_456_);
v_traces_458_ = lean_ctor_get(v_traceState_457_, 0);
lean_inc_ref(v_traces_458_);
lean_dec_ref(v_traceState_457_);
v___x_459_ = l_Lean_PersistentArray_toArray___redArg(v_traces_458_);
lean_dec_ref(v_traces_458_);
v_sz_460_ = lean_array_size(v___x_459_);
v___x_461_ = ((size_t)0ULL);
v___x_462_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4_spec__5(v_sz_460_, v___x_461_, v___x_459_);
v_msg_463_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_463_, 0, v_data_439_);
lean_ctor_set(v_msg_463_, 1, v_msg_441_);
lean_ctor_set(v_msg_463_, 2, v___x_462_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0_spec__0(v_msg_463_, v___y_442_, v___y_443_, v___x_455_, v___y_445_);
v___y_464_ = _res.v0;
v___y_465_ = _res.v1;
}
lean_dec_ref_known(v___x_455_, 3);
v___x_466_ = lean_st_ref_take(v___y_445_);
v_traceState_467_ = lean_ctor_get(v___x_466_, 4);
v_env_468_ = lean_ctor_get(v___x_466_, 0);
v_nextMacroScope_469_ = lean_ctor_get(v___x_466_, 1);
v_ngen_470_ = lean_ctor_get(v___x_466_, 2);
v_auxDeclNGen_471_ = lean_ctor_get(v___x_466_, 3);
v_cache_472_ = lean_ctor_get(v___x_466_, 5);
v_recordedDeps_473_ = lean_ctor_get(v___x_466_, 6);
v_messages_474_ = lean_ctor_get(v___x_466_, 7);
v_infoState_475_ = lean_ctor_get(v___x_466_, 8);
v_snapshotTasks_476_ = lean_ctor_get(v___x_466_, 9);
v_isSharedCheck_497_ = !lean_is_exclusive(v___x_466_);
if (v_isSharedCheck_497_ == 0)
{
v___x_478_ = v___x_466_;
v_isShared_479_ = v_isSharedCheck_497_;
goto v_resetjp_477_;
}
else
{
lean_inc(v_snapshotTasks_476_);
lean_inc(v_infoState_475_);
lean_inc(v_messages_474_);
lean_inc(v_recordedDeps_473_);
lean_inc(v_cache_472_);
lean_inc(v_traceState_467_);
lean_inc(v_auxDeclNGen_471_);
lean_inc(v_ngen_470_);
lean_inc(v_nextMacroScope_469_);
lean_inc(v_env_468_);
lean_dec(v___x_466_);
v___x_478_ = lean_box(0);
v_isShared_479_ = v_isSharedCheck_497_;
goto v_resetjp_477_;
}
v_resetjp_477_:
{
uint64_t v_tid_480_; lean_object* v___x_482_; uint8_t v_isShared_483_; uint8_t v_isSharedCheck_495_; 
v_tid_480_ = lean_ctor_get_uint64(v_traceState_467_, sizeof(void*)*1);
v_isSharedCheck_495_ = !lean_is_exclusive(v_traceState_467_);
if (v_isSharedCheck_495_ == 0)
{
lean_object* v_unused_496_; 
v_unused_496_ = lean_ctor_get(v_traceState_467_, 0);
lean_dec(v_unused_496_);
v___x_482_ = v_traceState_467_;
v_isShared_483_ = v_isSharedCheck_495_;
goto v_resetjp_481_;
}
else
{
lean_dec(v_traceState_467_);
v___x_482_ = lean_box(0);
v_isShared_483_ = v_isSharedCheck_495_;
goto v_resetjp_481_;
}
v_resetjp_481_:
{
lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_488_; 
v___x_484_ = lean_box(0);
v___x_485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_485_, 0, v_ref_440_);
lean_ctor_set(v___x_485_, 1, v___y_464_);
v___x_486_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_438_, v___x_485_);
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 0, v___x_486_);
v___x_488_ = v___x_482_;
goto v_reusejp_487_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v___x_486_);
lean_ctor_set_uint64(v_reuseFailAlloc_494_, sizeof(void*)*1, v_tid_480_);
v___x_488_ = v_reuseFailAlloc_494_;
goto v_reusejp_487_;
}
v_reusejp_487_:
{
lean_object* v___x_490_; 
if (v_isShared_479_ == 0)
{
lean_ctor_set(v___x_478_, 4, v___x_488_);
v___x_490_ = v___x_478_;
goto v_reusejp_489_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v_env_468_);
lean_ctor_set(v_reuseFailAlloc_493_, 1, v_nextMacroScope_469_);
lean_ctor_set(v_reuseFailAlloc_493_, 2, v_ngen_470_);
lean_ctor_set(v_reuseFailAlloc_493_, 3, v_auxDeclNGen_471_);
lean_ctor_set(v_reuseFailAlloc_493_, 4, v___x_488_);
lean_ctor_set(v_reuseFailAlloc_493_, 5, v_cache_472_);
lean_ctor_set(v_reuseFailAlloc_493_, 6, v_recordedDeps_473_);
lean_ctor_set(v_reuseFailAlloc_493_, 7, v_messages_474_);
lean_ctor_set(v_reuseFailAlloc_493_, 8, v_infoState_475_);
lean_ctor_set(v_reuseFailAlloc_493_, 9, v_snapshotTasks_476_);
v___x_490_ = v_reuseFailAlloc_493_;
goto v_reusejp_489_;
}
v_reusejp_489_:
{
lean_object* v___x_491_; uint8_t v_tag_492_; 
v___x_491_ = lean_st_ref_put(v___y_445_, v___x_490_);
v_tag_492_ = 0;
struct lean_results_1 _res = {v___x_484_, v_tag_492_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4___redArg___boxed(lean_object* v_oldTraces_498_, lean_object* v_data_499_, lean_object* v_ref_500_, lean_object* v_msg_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_){
_start:
{
lean_object* v_res_507_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4___redArg(v_oldTraces_498_, v_data_499_, v_ref_500_, v_msg_501_, v___y_502_, v___y_503_, v___y_504_, v___y_505_);
v_res_507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_507_, 0, _res.v0);
}
lean_dec(v___y_505_);
lean_dec_ref(v___y_504_);
lean_dec(v___y_503_);
lean_dec_ref(v___y_502_);
return v_res_507_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__6(lean_object* v_e_508_){
_start:
{
if (lean_ptr_tag(v_e_508_) == 0)
{
uint8_t v___x_509_; 
v___x_509_ = 2;
return v___x_509_;
}
else
{
uint8_t v___x_510_; 
v___x_510_ = 0;
return v___x_510_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__6___boxed(lean_object* v_e_511_){
_start:
{
uint8_t v_res_512_; lean_object* v_r_513_; 
v_res_512_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__6(v_e_511_);
lean_dec_ref(v_e_511_);
v_r_513_ = lean_box(v_res_512_);
return v_r_513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__7(lean_object* v_opts_514_, lean_object* v_opt_515_){
_start:
{
lean_object* v_name_516_; lean_object* v_defValue_517_; lean_object* v_map_518_; lean_object* v___x_519_; 
v_name_516_ = lean_ctor_get(v_opt_515_, 0);
v_defValue_517_ = lean_ctor_get(v_opt_515_, 1);
v_map_518_ = lean_ctor_get(v_opts_514_, 0);
v___x_519_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_518_, v_name_516_);
if (!lean_is_scalar(v___x_519_))
{
lean_object* v_val_520_; 
v_val_520_ = lean_ctor_get(v___x_519_, 0);
lean_inc(v_val_520_);
lean_dec_ref_known(v___x_519_, 1);
if (lean_obj_tag(v_val_520_) == 3)
{
lean_object* v_v_521_; 
v_v_521_ = lean_ctor_get(v_val_520_, 0);
lean_inc(v_v_521_);
lean_dec_ref_known(v_val_520_, 1);
return v_v_521_;
}
else
{
lean_dec(v_val_520_);
lean_inc(v_defValue_517_);
return v_defValue_517_;
}
}
else
{
lean_inc(v_defValue_517_);
return v_defValue_517_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__7___boxed(lean_object* v_opts_522_, lean_object* v_opt_523_){
_start:
{
lean_object* v_res_524_; 
v_res_524_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__7(v_opts_522_, v_opt_523_);
lean_dec_ref(v_opt_523_);
lean_dec_ref(v_opts_522_);
return v_res_524_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__5___redArg(lean_object* v_x_525_){
_start:
{
if (lean_ptr_tag(v_x_525_) == 0)
{
lean_object* v_a_527_; uint8_t v_tag_528_; 
v_a_527_ = lean_ctor_get(v_x_525_, 0);
v_tag_528_ = 1;
lean_inc(v_a_527_);
struct lean_results_1 _res = {v_a_527_, v_tag_528_};
return _res;
}
else
{
lean_object* v_a_529_; uint8_t v_tag_530_; 
v_a_529_ = lean_ctor_get(v_x_525_, 0);
v_tag_530_ = 0;
lean_inc(v_a_529_);
struct lean_results_1 _res = {v_a_529_, v_tag_530_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__5___redArg___boxed(lean_object* v_x_531_, lean_object* v___y_532_){
_start:
{
lean_object* v_res_533_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__5___redArg(v_x_531_);
v_res_533_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_533_, 0, _res.v0);
}
lean_dec_ref(v_x_531_);
return v_res_533_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4___closed__1(void){
_start:
{
lean_object* v___x_535_; lean_object* v___x_536_; 
v___x_535_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4___closed__0));
v___x_536_ = l_Lean_stringToMessageData(v___x_535_);
return v___x_536_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4(lean_object* v_cls_537_, uint8_t v_collapsed_538_, lean_object* v_tag_539_, lean_object* v_opts_540_, uint8_t v_clsEnabled_541_, lean_object* v_oldTraces_542_, lean_object* v_msg_543_, lean_object* v_resStartStop_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_){
_start:
{
lean_object* v_fst_560_; lean_object* v_snd_561_; lean_object* v___y_563_; lean_object* v___y_564_; lean_object* v_data_565_; lean_object* v_fst_570_; lean_object* v_snd_571_; lean_object* v___x_572_; uint8_t v___x_573_; lean_object* v___y_575_; lean_object* v_a_576_; uint8_t v___y_591_; double v___y_624_; 
v_fst_560_ = lean_ctor_get(v_resStartStop_544_, 0);
lean_inc(v_fst_560_);
v_snd_561_ = lean_ctor_get(v_resStartStop_544_, 1);
lean_inc(v_snd_561_);
lean_dec_ref(v_resStartStop_544_);
v_fst_570_ = lean_ctor_get(v_snd_561_, 0);
lean_inc(v_fst_570_);
v_snd_571_ = lean_ctor_get(v_snd_561_, 1);
lean_inc(v_snd_571_);
lean_dec(v_snd_561_);
v___x_572_ = l_Lean_trace_profiler;
v___x_573_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__3(v_opts_540_, v___x_572_);
if (v___x_573_ == 0)
{
v___y_591_ = v___x_573_;
goto v___jp_590_;
}
else
{
lean_object* v___x_629_; uint8_t v___x_630_; 
v___x_629_ = l_Lean_trace_profiler_useHeartbeats;
v___x_630_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__3(v_opts_540_, v___x_629_);
if (v___x_630_ == 0)
{
lean_object* v___x_631_; lean_object* v___x_632_; double v___x_633_; double v___x_634_; double v___x_635_; 
v___x_631_ = l_Lean_trace_profiler_threshold;
v___x_632_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__7(v_opts_540_, v___x_631_);
v___x_633_ = lean_float_of_nat(v___x_632_);
lean_dec(v___x_632_);
v___x_634_ = lean_float_of_bits(4652007308841189376ULL);
v___x_635_ = lean_float_div(v___x_633_, v___x_634_);
v___y_624_ = v___x_635_;
goto v___jp_623_;
}
else
{
lean_object* v___x_636_; lean_object* v___x_637_; double v___x_638_; 
v___x_636_ = l_Lean_trace_profiler_threshold;
v___x_637_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__7(v_opts_540_, v___x_636_);
v___x_638_ = lean_float_of_nat(v___x_637_);
lean_dec(v___x_637_);
v___y_624_ = v___x_638_;
goto v___jp_623_;
}
}
v___jp_562_:
{
lean_object* v___y_566_; uint8_t v___y_567_; 
lean_inc(v___y_564_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4___redArg(v_oldTraces_542_, v_data_565_, v___y_564_, v___y_563_, v___y_555_, v___y_556_, v___y_557_, v___y_558_);
v___y_566_ = _res.v0;
v___y_567_ = _res.v1;
}
if (v___y_567_ == 0)
{
lean_object* v___y_568_; uint8_t v___y_569_; 
lean_dec(v___y_566_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__5___redArg(v_fst_560_);
v___y_568_ = _res.v0;
v___y_569_ = _res.v1;
}
lean_dec(v_fst_560_);
struct lean_results_1 _res = {v___y_568_, v___y_569_};
return _res;
}
else
{
lean_dec(v_fst_560_);
struct lean_results_1 _res = {v___y_566_, v___y_567_};
return _res;
}
}
v___jp_574_:
{
uint8_t v_result_577_; lean_object* v___x_578_; lean_object* v___x_579_; double v___x_580_; lean_object* v_data_581_; 
v_result_577_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__6(v_fst_560_);
v___x_578_ = lean_box(v_result_577_);
v___x_579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_579_, 0, v___x_578_);
v___x_580_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_539_);
lean_inc_ref(v___x_579_);
lean_inc(v_cls_537_);
v_data_581_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_581_, 0, v_cls_537_);
lean_ctor_set(v_data_581_, 1, v___x_579_);
lean_ctor_set(v_data_581_, 2, v_tag_539_);
lean_ctor_set_float(v_data_581_, sizeof(void*)*3, v___x_580_);
lean_ctor_set_float(v_data_581_, sizeof(void*)*3 + 8, v___x_580_);
lean_ctor_set_uint8(v_data_581_, sizeof(void*)*3 + 16, v_collapsed_538_);
if (v___x_573_ == 0)
{
lean_dec_ref_known(v___x_579_, 1);
lean_dec(v_snd_571_);
lean_dec(v_fst_570_);
lean_dec_ref(v_tag_539_);
lean_dec(v_cls_537_);
v___y_563_ = v_a_576_;
v___y_564_ = v___y_575_;
v_data_565_ = v_data_581_;
goto v___jp_562_;
}
else
{
lean_object* v_data_582_; double v___x_583_; double v___x_584_; 
lean_dec_ref_known(v_data_581_, 3);
v_data_582_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_582_, 0, v_cls_537_);
lean_ctor_set(v_data_582_, 1, v___x_579_);
lean_ctor_set(v_data_582_, 2, v_tag_539_);
v___x_583_ = lean_unbox_float(v_fst_570_);
lean_dec(v_fst_570_);
lean_ctor_set_float(v_data_582_, sizeof(void*)*3, v___x_583_);
v___x_584_ = lean_unbox_float(v_snd_571_);
lean_dec(v_snd_571_);
lean_ctor_set_float(v_data_582_, sizeof(void*)*3 + 8, v___x_584_);
lean_ctor_set_uint8(v_data_582_, sizeof(void*)*3 + 16, v_collapsed_538_);
v___y_563_ = v_a_576_;
v___y_564_ = v___y_575_;
v_data_565_ = v_data_582_;
goto v___jp_562_;
}
}
v___jp_585_:
{
lean_object* v_ref_586_; lean_object* v___x_587_; 
v_ref_586_ = lean_ctor_get(v___y_557_, 2);
lean_inc(v___y_558_);
lean_inc_ref(v___y_557_);
lean_inc(v___y_556_);
lean_inc_ref(v___y_555_);
lean_inc(v___y_554_);
lean_inc_ref(v___y_553_);
lean_inc(v___y_552_);
lean_inc_ref(v___y_551_);
lean_inc(v___y_550_);
lean_inc(v___y_549_);
lean_inc_ref(v___y_548_);
lean_inc(v___y_547_);
lean_inc(v___y_546_);
lean_inc_ref(v___y_545_);
lean_inc(v_fst_560_);
v___x_587_ = lean_apply_16(v_msg_543_, v_fst_560_, v___y_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, lean_box(0));
if (lean_ptr_tag(v___x_587_) == 0)
{
lean_object* v_a_588_; 
v_a_588_ = lean_ctor_get(v___x_587_, 0);
lean_inc(v_a_588_);
lean_dec_ref_known(v___x_587_, 1);
v___y_575_ = v_ref_586_;
v_a_576_ = v_a_588_;
goto v___jp_574_;
}
else
{
lean_object* v___x_589_; 
lean_dec_ref_known(v___x_587_, 1);
v___x_589_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4___closed__1);
v___y_575_ = v_ref_586_;
v_a_576_ = v___x_589_;
goto v___jp_574_;
}
}
v___jp_590_:
{
if (v_clsEnabled_541_ == 0)
{
if (v___y_591_ == 0)
{
lean_object* v___x_592_; lean_object* v_traceState_593_; lean_object* v_env_594_; lean_object* v_nextMacroScope_595_; lean_object* v_ngen_596_; lean_object* v_auxDeclNGen_597_; lean_object* v_cache_598_; lean_object* v_recordedDeps_599_; lean_object* v_messages_600_; lean_object* v_infoState_601_; lean_object* v_snapshotTasks_602_; lean_object* v___x_604_; uint8_t v_isShared_605_; uint8_t v_isSharedCheck_622_; 
lean_dec(v_snd_571_);
lean_dec(v_fst_570_);
lean_dec_ref(v_msg_543_);
lean_dec_ref(v_tag_539_);
lean_dec(v_cls_537_);
v___x_592_ = lean_st_ref_take(v___y_558_);
v_traceState_593_ = lean_ctor_get(v___x_592_, 4);
v_env_594_ = lean_ctor_get(v___x_592_, 0);
v_nextMacroScope_595_ = lean_ctor_get(v___x_592_, 1);
v_ngen_596_ = lean_ctor_get(v___x_592_, 2);
v_auxDeclNGen_597_ = lean_ctor_get(v___x_592_, 3);
v_cache_598_ = lean_ctor_get(v___x_592_, 5);
v_recordedDeps_599_ = lean_ctor_get(v___x_592_, 6);
v_messages_600_ = lean_ctor_get(v___x_592_, 7);
v_infoState_601_ = lean_ctor_get(v___x_592_, 8);
v_snapshotTasks_602_ = lean_ctor_get(v___x_592_, 9);
v_isSharedCheck_622_ = !lean_is_exclusive(v___x_592_);
if (v_isSharedCheck_622_ == 0)
{
v___x_604_ = v___x_592_;
v_isShared_605_ = v_isSharedCheck_622_;
goto v_resetjp_603_;
}
else
{
lean_inc(v_snapshotTasks_602_);
lean_inc(v_infoState_601_);
lean_inc(v_messages_600_);
lean_inc(v_recordedDeps_599_);
lean_inc(v_cache_598_);
lean_inc(v_traceState_593_);
lean_inc(v_auxDeclNGen_597_);
lean_inc(v_ngen_596_);
lean_inc(v_nextMacroScope_595_);
lean_inc(v_env_594_);
lean_dec(v___x_592_);
v___x_604_ = lean_box(0);
v_isShared_605_ = v_isSharedCheck_622_;
goto v_resetjp_603_;
}
v_resetjp_603_:
{
uint64_t v_tid_606_; lean_object* v_traces_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_621_; 
v_tid_606_ = lean_ctor_get_uint64(v_traceState_593_, sizeof(void*)*1);
v_traces_607_ = lean_ctor_get(v_traceState_593_, 0);
v_isSharedCheck_621_ = !lean_is_exclusive(v_traceState_593_);
if (v_isSharedCheck_621_ == 0)
{
v___x_609_ = v_traceState_593_;
v_isShared_610_ = v_isSharedCheck_621_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_traces_607_);
lean_dec(v_traceState_593_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_621_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
lean_object* v___x_611_; lean_object* v___x_613_; 
v___x_611_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_542_, v_traces_607_);
lean_dec_ref(v_traces_607_);
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 0, v___x_611_);
v___x_613_ = v___x_609_;
goto v_reusejp_612_;
}
else
{
lean_object* v_reuseFailAlloc_620_; 
v_reuseFailAlloc_620_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_620_, 0, v___x_611_);
lean_ctor_set_uint64(v_reuseFailAlloc_620_, sizeof(void*)*1, v_tid_606_);
v___x_613_ = v_reuseFailAlloc_620_;
goto v_reusejp_612_;
}
v_reusejp_612_:
{
lean_object* v___x_615_; 
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 4, v___x_613_);
v___x_615_ = v___x_604_;
goto v_reusejp_614_;
}
else
{
lean_object* v_reuseFailAlloc_619_; 
v_reuseFailAlloc_619_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_619_, 0, v_env_594_);
lean_ctor_set(v_reuseFailAlloc_619_, 1, v_nextMacroScope_595_);
lean_ctor_set(v_reuseFailAlloc_619_, 2, v_ngen_596_);
lean_ctor_set(v_reuseFailAlloc_619_, 3, v_auxDeclNGen_597_);
lean_ctor_set(v_reuseFailAlloc_619_, 4, v___x_613_);
lean_ctor_set(v_reuseFailAlloc_619_, 5, v_cache_598_);
lean_ctor_set(v_reuseFailAlloc_619_, 6, v_recordedDeps_599_);
lean_ctor_set(v_reuseFailAlloc_619_, 7, v_messages_600_);
lean_ctor_set(v_reuseFailAlloc_619_, 8, v_infoState_601_);
lean_ctor_set(v_reuseFailAlloc_619_, 9, v_snapshotTasks_602_);
v___x_615_ = v_reuseFailAlloc_619_;
goto v_reusejp_614_;
}
v_reusejp_614_:
{
lean_object* v___x_616_; lean_object* v___y_617_; uint8_t v___y_618_; 
v___x_616_ = lean_st_ref_put(v___y_558_, v___x_615_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__5___redArg(v_fst_560_);
v___y_617_ = _res.v0;
v___y_618_ = _res.v1;
}
lean_dec(v_fst_560_);
struct lean_results_1 _res = {v___y_617_, v___y_618_};
return _res;
}
}
}
}
}
else
{
goto v___jp_585_;
}
}
else
{
goto v___jp_585_;
}
}
v___jp_623_:
{
double v___x_625_; double v___x_626_; double v___x_627_; uint8_t v___x_628_; 
v___x_625_ = lean_unbox_float(v_snd_571_);
v___x_626_ = lean_unbox_float(v_fst_570_);
v___x_627_ = lean_float_sub(v___x_625_, v___x_626_);
v___x_628_ = lean_float_decLt(v___y_624_, v___x_627_);
v___y_591_ = v___x_628_;
goto v___jp_590_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4___boxed(lean_object** _args){
lean_object* v_cls_639_ = _args[0];
lean_object* v_collapsed_640_ = _args[1];
lean_object* v_tag_641_ = _args[2];
lean_object* v_opts_642_ = _args[3];
lean_object* v_clsEnabled_643_ = _args[4];
lean_object* v_oldTraces_644_ = _args[5];
lean_object* v_msg_645_ = _args[6];
lean_object* v_resStartStop_646_ = _args[7];
lean_object* v___y_647_ = _args[8];
lean_object* v___y_648_ = _args[9];
lean_object* v___y_649_ = _args[10];
lean_object* v___y_650_ = _args[11];
lean_object* v___y_651_ = _args[12];
lean_object* v___y_652_ = _args[13];
lean_object* v___y_653_ = _args[14];
lean_object* v___y_654_ = _args[15];
lean_object* v___y_655_ = _args[16];
lean_object* v___y_656_ = _args[17];
lean_object* v___y_657_ = _args[18];
lean_object* v___y_658_ = _args[19];
lean_object* v___y_659_ = _args[20];
lean_object* v___y_660_ = _args[21];
lean_object* v___y_661_ = _args[22];
_start:
{
uint8_t v_collapsed_boxed_662_; uint8_t v_clsEnabled_boxed_663_; lean_object* v_res_664_; 
v_collapsed_boxed_662_ = lean_unbox(v_collapsed_640_);
v_clsEnabled_boxed_663_ = lean_unbox(v_clsEnabled_643_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4(v_cls_639_, v_collapsed_boxed_662_, v_tag_641_, v_opts_642_, v_clsEnabled_boxed_663_, v_oldTraces_644_, v_msg_645_, v_resStartStop_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_, v___y_651_, v___y_652_, v___y_653_, v___y_654_, v___y_655_, v___y_656_, v___y_657_, v___y_658_, v___y_659_, v___y_660_);
v_res_664_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_664_, 0, _res.v0);
}
lean_dec(v___y_660_);
lean_dec_ref(v___y_659_);
lean_dec(v___y_658_);
lean_dec_ref(v___y_657_);
lean_dec(v___y_656_);
lean_dec_ref(v___y_655_);
lean_dec(v___y_654_);
lean_dec_ref(v___y_653_);
lean_dec(v___y_652_);
lean_dec(v___y_651_);
lean_dec_ref(v___y_650_);
lean_dec(v___y_649_);
lean_dec(v___y_648_);
lean_dec_ref(v___y_647_);
lean_dec_ref(v_opts_642_);
return v_res_664_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___redArg(lean_object* v_cls_668_, lean_object* v_msg_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_){
_start:
{
lean_object* v_ref_675_; lean_object* v___y_676_; uint8_t v___y_677_; lean_object* v___x_678_; lean_object* v_traceState_679_; lean_object* v_env_680_; lean_object* v_nextMacroScope_681_; lean_object* v_ngen_682_; lean_object* v_auxDeclNGen_683_; lean_object* v_cache_684_; lean_object* v_recordedDeps_685_; lean_object* v_messages_686_; lean_object* v_infoState_687_; lean_object* v_snapshotTasks_688_; lean_object* v___x_690_; uint8_t v_isShared_691_; uint8_t v_isSharedCheck_716_; 
v_ref_675_ = lean_ctor_get(v___y_672_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0_spec__0(v_msg_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_);
v___y_676_ = _res.v0;
v___y_677_ = _res.v1;
}
v___x_678_ = lean_st_ref_take(v___y_673_);
v_traceState_679_ = lean_ctor_get(v___x_678_, 4);
v_env_680_ = lean_ctor_get(v___x_678_, 0);
v_nextMacroScope_681_ = lean_ctor_get(v___x_678_, 1);
v_ngen_682_ = lean_ctor_get(v___x_678_, 2);
v_auxDeclNGen_683_ = lean_ctor_get(v___x_678_, 3);
v_cache_684_ = lean_ctor_get(v___x_678_, 5);
v_recordedDeps_685_ = lean_ctor_get(v___x_678_, 6);
v_messages_686_ = lean_ctor_get(v___x_678_, 7);
v_infoState_687_ = lean_ctor_get(v___x_678_, 8);
v_snapshotTasks_688_ = lean_ctor_get(v___x_678_, 9);
v_isSharedCheck_716_ = !lean_is_exclusive(v___x_678_);
if (v_isSharedCheck_716_ == 0)
{
v___x_690_ = v___x_678_;
v_isShared_691_ = v_isSharedCheck_716_;
goto v_resetjp_689_;
}
else
{
lean_inc(v_snapshotTasks_688_);
lean_inc(v_infoState_687_);
lean_inc(v_messages_686_);
lean_inc(v_recordedDeps_685_);
lean_inc(v_cache_684_);
lean_inc(v_traceState_679_);
lean_inc(v_auxDeclNGen_683_);
lean_inc(v_ngen_682_);
lean_inc(v_nextMacroScope_681_);
lean_inc(v_env_680_);
lean_dec(v___x_678_);
v___x_690_ = lean_box(0);
v_isShared_691_ = v_isSharedCheck_716_;
goto v_resetjp_689_;
}
v_resetjp_689_:
{
uint64_t v_tid_692_; lean_object* v_traces_693_; lean_object* v___x_695_; uint8_t v_isShared_696_; uint8_t v_isSharedCheck_715_; 
v_tid_692_ = lean_ctor_get_uint64(v_traceState_679_, sizeof(void*)*1);
v_traces_693_ = lean_ctor_get(v_traceState_679_, 0);
v_isSharedCheck_715_ = !lean_is_exclusive(v_traceState_679_);
if (v_isSharedCheck_715_ == 0)
{
v___x_695_ = v_traceState_679_;
v_isShared_696_ = v_isSharedCheck_715_;
goto v_resetjp_694_;
}
else
{
lean_inc(v_traces_693_);
lean_dec(v_traceState_679_);
v___x_695_ = lean_box(0);
v_isShared_696_ = v_isSharedCheck_715_;
goto v_resetjp_694_;
}
v_resetjp_694_:
{
lean_object* v___x_697_; lean_object* v___x_698_; double v___x_699_; uint8_t v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_708_; 
v___x_697_ = lean_box(0);
v___x_698_ = lean_box(0);
v___x_699_ = lean_float_of_bits(0ULL);
v___x_700_ = 0;
v___x_701_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___redArg___closed__0));
v___x_702_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_702_, 0, v_cls_668_);
lean_ctor_set(v___x_702_, 1, v___x_698_);
lean_ctor_set(v___x_702_, 2, v___x_701_);
lean_ctor_set_float(v___x_702_, sizeof(void*)*3, v___x_699_);
lean_ctor_set_float(v___x_702_, sizeof(void*)*3 + 8, v___x_699_);
lean_ctor_set_uint8(v___x_702_, sizeof(void*)*3 + 16, v___x_700_);
v___x_703_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___redArg___closed__1));
v___x_704_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_704_, 0, v___x_702_);
lean_ctor_set(v___x_704_, 1, v___y_676_);
lean_ctor_set(v___x_704_, 2, v___x_703_);
lean_inc(v_ref_675_);
v___x_705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_705_, 0, v_ref_675_);
lean_ctor_set(v___x_705_, 1, v___x_704_);
v___x_706_ = l_Lean_PersistentArray_push___redArg(v_traces_693_, v___x_705_);
if (v_isShared_696_ == 0)
{
lean_ctor_set(v___x_695_, 0, v___x_706_);
v___x_708_ = v___x_695_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_714_; 
v_reuseFailAlloc_714_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_714_, 0, v___x_706_);
lean_ctor_set_uint64(v_reuseFailAlloc_714_, sizeof(void*)*1, v_tid_692_);
v___x_708_ = v_reuseFailAlloc_714_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
lean_object* v___x_710_; 
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 4, v___x_708_);
v___x_710_ = v___x_690_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_713_; 
v_reuseFailAlloc_713_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_713_, 0, v_env_680_);
lean_ctor_set(v_reuseFailAlloc_713_, 1, v_nextMacroScope_681_);
lean_ctor_set(v_reuseFailAlloc_713_, 2, v_ngen_682_);
lean_ctor_set(v_reuseFailAlloc_713_, 3, v_auxDeclNGen_683_);
lean_ctor_set(v_reuseFailAlloc_713_, 4, v___x_708_);
lean_ctor_set(v_reuseFailAlloc_713_, 5, v_cache_684_);
lean_ctor_set(v_reuseFailAlloc_713_, 6, v_recordedDeps_685_);
lean_ctor_set(v_reuseFailAlloc_713_, 7, v_messages_686_);
lean_ctor_set(v_reuseFailAlloc_713_, 8, v_infoState_687_);
lean_ctor_set(v_reuseFailAlloc_713_, 9, v_snapshotTasks_688_);
v___x_710_ = v_reuseFailAlloc_713_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
lean_object* v___x_711_; uint8_t v_tag_712_; 
v___x_711_ = lean_st_ref_put(v___y_673_, v___x_710_);
v_tag_712_ = 0;
struct lean_results_1 _res = {v___x_697_, v_tag_712_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___redArg___boxed(lean_object* v_cls_717_, lean_object* v_msg_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_){
_start:
{
lean_object* v_res_724_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___redArg(v_cls_717_, v_msg_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_);
v_res_724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_724_, 0, _res.v0);
}
lean_dec(v___y_722_);
lean_dec_ref(v___y_721_);
lean_dec(v___y_720_);
lean_dec_ref(v___y_719_);
return v_res_724_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__6(void){
_start:
{
lean_object* v_cls_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
v_cls_735_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__3));
v___x_736_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__5));
v___x_737_ = l_Lean_Name_append(v___x_736_, v_cls_735_);
return v___x_737_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__8(void){
_start:
{
lean_object* v___x_739_; lean_object* v___x_740_; 
v___x_739_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__7));
v___x_740_ = l_Lean_stringToMessageData(v___x_739_);
return v___x_740_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1(lean_object* v_as_741_, size_t v_sz_742_, size_t v_i_743_, lean_object* v_b_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_){
_start:
{
lean_object* v_a_761_; uint8_t v___x_766_; 
v___x_766_ = lean_usize_dec_lt(v_i_743_, v_sz_742_);
if (v___x_766_ == 0)
{
uint8_t v_tag_767_; 
v_tag_767_ = 0;
struct lean_results_1 _res = {v_b_744_, v_tag_767_};
return _res;
}
else
{
lean_object* v_a_768_; lean_object* v_toCold_769_; lean_object* v_options_770_; lean_object* v_fst_771_; lean_object* v_snd_772_; lean_object* v___x_774_; uint8_t v_isShared_775_; uint8_t v_isSharedCheck_804_; 
v_a_768_ = lean_array_uget(v_as_741_, v_i_743_);
v_toCold_769_ = lean_ctor_get(v___y_757_, 0);
v_options_770_ = lean_ctor_get(v_toCold_769_, 2);
v_fst_771_ = lean_ctor_get(v_a_768_, 0);
v_snd_772_ = lean_ctor_get(v_a_768_, 1);
v_isSharedCheck_804_ = !lean_is_exclusive(v_a_768_);
if (v_isSharedCheck_804_ == 0)
{
v___x_774_ = v_a_768_;
v_isShared_775_ = v_isSharedCheck_804_;
goto v_resetjp_773_;
}
else
{
lean_inc(v_snd_772_);
lean_inc(v_fst_771_);
lean_dec(v_a_768_);
v___x_774_ = lean_box(0);
v_isShared_775_ = v_isSharedCheck_804_;
goto v_resetjp_773_;
}
v_resetjp_773_:
{
lean_object* v_inheritedTraceOptions_776_; uint8_t v_hasTrace_777_; lean_object* v___x_778_; 
v_inheritedTraceOptions_776_ = lean_ctor_get(v_toCold_769_, 11);
v_hasTrace_777_ = lean_ctor_get_uint8(v_options_770_, sizeof(void*)*1);
v___x_778_ = lean_box(0);
if (v_hasTrace_777_ == 0)
{
lean_del_object(v___x_774_);
lean_dec(v_snd_772_);
lean_dec(v_fst_771_);
v_a_761_ = v___x_778_;
goto v___jp_760_;
}
else
{
lean_object* v_cls_779_; lean_object* v___x_780_; uint8_t v___x_781_; 
v_cls_779_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__3));
v___x_780_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__6);
v___x_781_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_776_, v_options_770_, v___x_780_);
if (v___x_781_ == 0)
{
lean_del_object(v___x_774_);
lean_dec(v_snd_772_);
lean_dec(v_fst_771_);
v_a_761_ = v___x_778_;
goto v___jp_760_;
}
else
{
lean_object* v_w_782_; lean_object* v_bv_783_; lean_object* v___x_785_; uint8_t v_isShared_786_; uint8_t v_isSharedCheck_803_; 
v_w_782_ = lean_ctor_get(v_snd_772_, 0);
v_bv_783_ = lean_ctor_get(v_snd_772_, 1);
v_isSharedCheck_803_ = !lean_is_exclusive(v_snd_772_);
if (v_isSharedCheck_803_ == 0)
{
v___x_785_ = v_snd_772_;
v_isShared_786_ = v_isSharedCheck_803_;
goto v_resetjp_784_;
}
else
{
lean_inc(v_bv_783_);
lean_inc(v_w_782_);
lean_dec(v_snd_772_);
v___x_785_ = lean_box(0);
v_isShared_786_ = v_isSharedCheck_803_;
goto v_resetjp_784_;
}
v_resetjp_784_:
{
lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_790_; 
v___x_787_ = l_Lean_MessageData_ofExpr(v_fst_771_);
v___x_788_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__8);
if (v_isShared_786_ == 0)
{
lean_ctor_set_tag(v___x_785_, 8);
lean_ctor_set(v___x_785_, 1, v___x_788_);
lean_ctor_set(v___x_785_, 0, v___x_787_);
v___x_790_ = v___x_785_;
goto v_reusejp_789_;
}
else
{
lean_object* v_reuseFailAlloc_802_; 
v_reuseFailAlloc_802_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_802_, 0, v___x_787_);
lean_ctor_set(v_reuseFailAlloc_802_, 1, v___x_788_);
v___x_790_ = v_reuseFailAlloc_802_;
goto v_reusejp_789_;
}
v_reusejp_789_:
{
lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_798_; 
v___x_791_ = l_BitVec_repr(v_w_782_, v_bv_783_);
lean_dec(v_w_782_);
v___x_792_ = l_Std_Format_defWidth;
v___x_793_ = lean_unsigned_to_nat(0u);
v___x_794_ = l_Std_Format_pretty(v___x_791_, v___x_792_, v___x_793_, v___x_793_);
v___x_795_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_795_, 0, v___x_794_);
v___x_796_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_796_, 0, v___x_795_);
if (v_isShared_775_ == 0)
{
lean_ctor_set_tag(v___x_774_, 8);
lean_ctor_set(v___x_774_, 1, v___x_796_);
lean_ctor_set(v___x_774_, 0, v___x_790_);
v___x_798_ = v___x_774_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v___x_790_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v___x_796_);
v___x_798_ = v_reuseFailAlloc_801_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
lean_object* v___y_799_; uint8_t v___y_800_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___redArg(v_cls_779_, v___x_798_, v___y_755_, v___y_756_, v___y_757_, v___y_758_);
v___y_799_ = _res.v0;
v___y_800_ = _res.v1;
}
if (v___y_800_ == 0)
{
lean_dec(v___y_799_);
v_a_761_ = v___x_778_;
goto v___jp_760_;
}
else
{
struct lean_results_1 _res = {v___y_799_, v___y_800_};
return _res;
}
}
}
}
}
}
}
}
v___jp_760_:
{
size_t v___x_762_; size_t v___x_763_; 
v___x_762_ = ((size_t)1ULL);
v___x_763_ = lean_usize_add(v_i_743_, v___x_762_);
v_i_743_ = v___x_763_;
v_b_744_ = v_a_761_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___boxed(lean_object** _args){
lean_object* v_as_805_ = _args[0];
lean_object* v_sz_806_ = _args[1];
lean_object* v_i_807_ = _args[2];
lean_object* v_b_808_ = _args[3];
lean_object* v___y_809_ = _args[4];
lean_object* v___y_810_ = _args[5];
lean_object* v___y_811_ = _args[6];
lean_object* v___y_812_ = _args[7];
lean_object* v___y_813_ = _args[8];
lean_object* v___y_814_ = _args[9];
lean_object* v___y_815_ = _args[10];
lean_object* v___y_816_ = _args[11];
lean_object* v___y_817_ = _args[12];
lean_object* v___y_818_ = _args[13];
lean_object* v___y_819_ = _args[14];
lean_object* v___y_820_ = _args[15];
lean_object* v___y_821_ = _args[16];
lean_object* v___y_822_ = _args[17];
lean_object* v___y_823_ = _args[18];
_start:
{
size_t v_sz_boxed_824_; size_t v_i_boxed_825_; lean_object* v_res_826_; 
v_sz_boxed_824_ = lean_unbox_usize(v_sz_806_);
lean_dec(v_sz_806_);
v_i_boxed_825_ = lean_unbox_usize(v_i_807_);
lean_dec(v_i_807_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1(v_as_805_, v_sz_boxed_824_, v_i_boxed_825_, v_b_808_, v___y_809_, v___y_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_, v___y_820_, v___y_821_, v___y_822_);
v_res_826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_826_, 0, _res.v0);
}
lean_dec(v___y_822_);
lean_dec_ref(v___y_821_);
lean_dec(v___y_820_);
lean_dec_ref(v___y_819_);
lean_dec(v___y_818_);
lean_dec_ref(v___y_817_);
lean_dec(v___y_816_);
lean_dec_ref(v___y_815_);
lean_dec(v___y_814_);
lean_dec(v___y_813_);
lean_dec_ref(v___y_812_);
lean_dec(v___y_811_);
lean_dec(v___y_810_);
lean_dec_ref(v___y_809_);
lean_dec_ref(v_as_805_);
return v_res_826_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel(lean_object* v_cex_830_, lean_object* v_a_831_, lean_object* v_a_832_, lean_object* v_a_833_, lean_object* v_a_834_, lean_object* v_a_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_){
_start:
{
lean_object* v_____do__lift_847_; lean_object* v___y_848_; lean_object* v___y_849_; lean_object* v___y_850_; lean_object* v___y_851_; lean_object* v___y_852_; lean_object* v___y_853_; lean_object* v___y_854_; lean_object* v___y_855_; lean_object* v___y_856_; lean_object* v___y_857_; lean_object* v___y_858_; lean_object* v___y_859_; lean_object* v___y_860_; lean_object* v___y_861_; lean_object* v_toCold_868_; lean_object* v_options_869_; uint8_t v_hasTrace_870_; 
v_toCold_868_ = lean_ctor_get(v_a_843_, 0);
v_options_869_ = lean_ctor_get(v_toCold_868_, 2);
v_hasTrace_870_ = lean_ctor_get_uint8(v_options_869_, sizeof(void*)*1);
if (v_hasTrace_870_ == 0)
{
lean_object* v___y_871_; uint8_t v___y_872_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations___redArg(v_cex_830_);
v___y_871_ = _res.v0;
v___y_872_ = _res.v1;
}
v_____do__lift_847_ = v___y_871_;
v___y_848_ = v_a_831_;
v___y_849_ = v_a_832_;
v___y_850_ = v_a_833_;
v___y_851_ = v_a_834_;
v___y_852_ = v_a_835_;
v___y_853_ = v_a_836_;
v___y_854_ = v_a_837_;
v___y_855_ = v_a_838_;
v___y_856_ = v_a_839_;
v___y_857_ = v_a_840_;
v___y_858_ = v_a_841_;
v___y_859_ = v_a_842_;
v___y_860_ = v_a_843_;
v___y_861_ = v_a_844_;
goto v___jp_846_;
}
else
{
lean_object* v_inheritedTraceOptions_873_; lean_object* v___f_874_; lean_object* v_cls_875_; lean_object* v___x_876_; lean_object* v___x_877_; uint8_t v___x_878_; lean_object* v___y_880_; lean_object* v___y_881_; lean_object* v_a_882_; lean_object* v___y_896_; lean_object* v___y_897_; lean_object* v_a_898_; lean_object* v___y_901_; lean_object* v___y_902_; lean_object* v_a_903_; lean_object* v___y_914_; lean_object* v___y_915_; lean_object* v_a_916_; 
v_inheritedTraceOptions_873_ = lean_ctor_get(v_toCold_868_, 11);
v___f_874_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___closed__0));
v_cls_875_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__3));
v___x_876_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___redArg___closed__0));
v___x_877_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__6);
v___x_878_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_873_, v_options_869_, v___x_877_);
if (v___x_878_ == 0)
{
lean_object* v___x_941_; uint8_t v___x_942_; 
v___x_941_ = l_Lean_trace_profiler;
v___x_942_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__3(v_options_869_, v___x_941_);
if (v___x_942_ == 0)
{
lean_object* v___y_943_; uint8_t v___y_944_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations___redArg(v_cex_830_);
v___y_943_ = _res.v0;
v___y_944_ = _res.v1;
}
v_____do__lift_847_ = v___y_943_;
v___y_848_ = v_a_831_;
v___y_849_ = v_a_832_;
v___y_850_ = v_a_833_;
v___y_851_ = v_a_834_;
v___y_852_ = v_a_835_;
v___y_853_ = v_a_836_;
v___y_854_ = v_a_837_;
v___y_855_ = v_a_838_;
v___y_856_ = v_a_839_;
v___y_857_ = v_a_840_;
v___y_858_ = v_a_841_;
v___y_859_ = v_a_842_;
v___y_860_ = v_a_843_;
v___y_861_ = v_a_844_;
goto v___jp_846_;
}
else
{
goto v___jp_918_;
}
}
else
{
goto v___jp_918_;
}
v___jp_879_:
{
lean_object* v___x_883_; double v___x_884_; double v___x_885_; double v___x_886_; double v___x_887_; double v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; 
v___x_883_ = lean_io_mono_nanos_now();
v___x_884_ = lean_float_of_nat(v___y_881_);
lean_dec(v___y_881_);
v___x_885_ = lean_float_of_bits(4741671816366391296ULL);
v___x_886_ = lean_float_div(v___x_884_, v___x_885_);
v___x_887_ = lean_float_of_nat(v___x_883_);
lean_dec(v___x_883_);
v___x_888_ = lean_float_div(v___x_887_, v___x_885_);
v___x_889_ = lean_box_float(v___x_886_);
v___x_890_ = lean_box_float(v___x_888_);
v___x_891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_891_, 0, v___x_889_);
lean_ctor_set(v___x_891_, 1, v___x_890_);
v___x_892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_892_, 0, v_a_882_);
lean_ctor_set(v___x_892_, 1, v___x_891_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4(v_cls_875_, v_hasTrace_870_, v___x_876_, v_options_869_, v___x_878_, v___y_880_, v___f_874_, v___x_892_, v_a_831_, v_a_832_, v_a_833_, v_a_834_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_);
}
v___jp_895_:
{
lean_object* v___x_899_; 
v___x_899_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_899_, 0, v_a_898_);
v___y_880_ = v___y_896_;
v___y_881_ = v___y_897_;
v_a_882_ = v___x_899_;
goto v___jp_879_;
}
v___jp_900_:
{
lean_object* v___x_904_; double v___x_905_; double v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; 
v___x_904_ = lean_io_get_num_heartbeats();
v___x_905_ = lean_float_of_nat(v___y_902_);
lean_dec(v___y_902_);
v___x_906_ = lean_float_of_nat(v___x_904_);
lean_dec(v___x_904_);
v___x_907_ = lean_box_float(v___x_905_);
v___x_908_ = lean_box_float(v___x_906_);
v___x_909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_909_, 0, v___x_907_);
lean_ctor_set(v___x_909_, 1, v___x_908_);
v___x_910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_910_, 0, v_a_903_);
lean_ctor_set(v___x_910_, 1, v___x_909_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4(v_cls_875_, v_hasTrace_870_, v___x_876_, v_options_869_, v___x_878_, v___y_901_, v___f_874_, v___x_910_, v_a_831_, v_a_832_, v_a_833_, v_a_834_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_);
}
v___jp_913_:
{
lean_object* v___x_917_; 
v___x_917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_917_, 0, v_a_916_);
v___y_901_ = v___y_914_;
v___y_902_ = v___y_915_;
v_a_903_ = v___x_917_;
goto v___jp_900_;
}
v___jp_918_:
{
lean_object* v___y_919_; uint8_t v___y_920_; lean_object* v___x_921_; uint8_t v___x_922_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg(v_a_844_);
v___y_919_ = _res.v0;
v___y_920_ = _res.v1;
}
v___x_921_ = l_Lean_trace_profiler_useHeartbeats;
v___x_922_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__3(v_options_869_, v___x_921_);
if (v___x_922_ == 0)
{
lean_object* v___x_923_; lean_object* v___y_924_; uint8_t v___y_925_; lean_object* v___x_926_; size_t v_sz_927_; size_t v___x_928_; lean_object* v___y_929_; uint8_t v___y_930_; 
v___x_923_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations___redArg(v_cex_830_);
v___y_924_ = _res.v0;
v___y_925_ = _res.v1;
}
v___x_926_ = lean_box(0);
v_sz_927_ = lean_array_size(v___y_924_);
v___x_928_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1(v___y_924_, v_sz_927_, v___x_928_, v___x_926_, v_a_831_, v_a_832_, v_a_833_, v_a_834_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_);
v___y_929_ = _res.v0;
v___y_930_ = _res.v1;
}
lean_dec(v___y_924_);
if (v___y_930_ == 0)
{
lean_object* v___x_931_; 
lean_dec(v___y_929_);
v___x_931_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___closed__1));
v___y_880_ = v___y_919_;
v___y_881_ = v___x_923_;
v_a_882_ = v___x_931_;
goto v___jp_879_;
}
else
{
v___y_896_ = v___y_919_;
v___y_897_ = v___x_923_;
v_a_898_ = v___y_929_;
goto v___jp_895_;
}
}
else
{
lean_object* v___x_932_; lean_object* v___y_933_; uint8_t v___y_934_; lean_object* v___x_935_; size_t v_sz_936_; size_t v___x_937_; lean_object* v___y_938_; uint8_t v___y_939_; 
v___x_932_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations___redArg(v_cex_830_);
v___y_933_ = _res.v0;
v___y_934_ = _res.v1;
}
v___x_935_ = lean_box(0);
v_sz_936_ = lean_array_size(v___y_933_);
v___x_937_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1(v___y_933_, v_sz_936_, v___x_937_, v___x_935_, v_a_831_, v_a_832_, v_a_833_, v_a_834_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_);
v___y_938_ = _res.v0;
v___y_939_ = _res.v1;
}
lean_dec(v___y_933_);
if (v___y_939_ == 0)
{
lean_object* v___x_940_; 
lean_dec(v___y_938_);
v___x_940_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___closed__1));
v___y_901_ = v___y_919_;
v___y_902_ = v___x_932_;
v_a_903_ = v___x_940_;
goto v___jp_900_;
}
else
{
v___y_914_ = v___y_919_;
v___y_915_ = v___x_932_;
v_a_916_ = v___y_938_;
goto v___jp_913_;
}
}
}
}
v___jp_846_:
{
lean_object* v___x_862_; size_t v_sz_863_; size_t v___x_864_; lean_object* v___y_865_; uint8_t v___y_866_; 
v___x_862_ = lean_box(0);
v_sz_863_ = lean_array_size(v_____do__lift_847_);
v___x_864_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1(v_____do__lift_847_, v_sz_863_, v___x_864_, v___x_862_, v___y_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_, v___y_861_);
v___y_865_ = _res.v0;
v___y_866_ = _res.v1;
}
lean_dec_ref(v_____do__lift_847_);
if (v___y_866_ == 0)
{
uint8_t v_tag_867_; 
lean_dec(v___y_865_);
v_tag_867_ = 0;
struct lean_results_1 _res = {v___x_862_, v_tag_867_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_865_, v___y_866_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel___boxed(lean_object* v_cex_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_){
_start:
{
lean_object* v_res_961_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel(v_cex_945_, v_a_946_, v_a_947_, v_a_948_, v_a_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_, v_a_958_, v_a_959_);
v_res_961_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_961_, 0, _res.v0);
}
lean_dec(v_a_959_);
lean_dec_ref(v_a_958_);
lean_dec(v_a_957_);
lean_dec_ref(v_a_956_);
lean_dec(v_a_955_);
lean_dec_ref(v_a_954_);
lean_dec(v_a_953_);
lean_dec_ref(v_a_952_);
lean_dec(v_a_951_);
lean_dec(v_a_950_);
lean_dec_ref(v_a_949_);
lean_dec(v_a_948_);
lean_dec(v_a_947_);
lean_dec_ref(v_a_946_);
lean_dec_ref(v_cex_945_);
return v_res_961_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0(lean_object* v_cls_962_, lean_object* v_msg_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___redArg(v_cls_962_, v_msg_963_, v___y_974_, v___y_975_, v___y_976_, v___y_977_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___boxed(lean_object** _args){
lean_object* v_cls_981_ = _args[0];
lean_object* v_msg_982_ = _args[1];
lean_object* v___y_983_ = _args[2];
lean_object* v___y_984_ = _args[3];
lean_object* v___y_985_ = _args[4];
lean_object* v___y_986_ = _args[5];
lean_object* v___y_987_ = _args[6];
lean_object* v___y_988_ = _args[7];
lean_object* v___y_989_ = _args[8];
lean_object* v___y_990_ = _args[9];
lean_object* v___y_991_ = _args[10];
lean_object* v___y_992_ = _args[11];
lean_object* v___y_993_ = _args[12];
lean_object* v___y_994_ = _args[13];
lean_object* v___y_995_ = _args[14];
lean_object* v___y_996_ = _args[15];
lean_object* v___y_997_ = _args[16];
_start:
{
lean_object* v_res_998_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0(v_cls_981_, v_msg_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_);
v_res_998_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_998_, 0, _res.v0);
}
lean_dec(v___y_996_);
lean_dec_ref(v___y_995_);
lean_dec(v___y_994_);
lean_dec_ref(v___y_993_);
lean_dec(v___y_992_);
lean_dec_ref(v___y_991_);
lean_dec(v___y_990_);
lean_dec_ref(v___y_989_);
lean_dec(v___y_988_);
lean_dec(v___y_987_);
lean_dec_ref(v___y_986_);
lean_dec(v___y_985_);
lean_dec(v___y_984_);
lean_dec_ref(v___y_983_);
return v_res_998_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__5(lean_object* v_00_u03b1_999_, lean_object* v_x_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__5___redArg(v_x_1000_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__5___boxed(lean_object** _args){
lean_object* v_00_u03b1_1018_ = _args[0];
lean_object* v_x_1019_ = _args[1];
lean_object* v___y_1020_ = _args[2];
lean_object* v___y_1021_ = _args[3];
lean_object* v___y_1022_ = _args[4];
lean_object* v___y_1023_ = _args[5];
lean_object* v___y_1024_ = _args[6];
lean_object* v___y_1025_ = _args[7];
lean_object* v___y_1026_ = _args[8];
lean_object* v___y_1027_ = _args[9];
lean_object* v___y_1028_ = _args[10];
lean_object* v___y_1029_ = _args[11];
lean_object* v___y_1030_ = _args[12];
lean_object* v___y_1031_ = _args[13];
lean_object* v___y_1032_ = _args[14];
lean_object* v___y_1033_ = _args[15];
lean_object* v___y_1034_ = _args[16];
_start:
{
lean_object* v_res_1035_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__5(v_00_u03b1_1018_, v_x_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_);
v_res_1035_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1035_, 0, _res.v0);
}
lean_dec(v___y_1033_);
lean_dec_ref(v___y_1032_);
lean_dec(v___y_1031_);
lean_dec_ref(v___y_1030_);
lean_dec(v___y_1029_);
lean_dec_ref(v___y_1028_);
lean_dec(v___y_1027_);
lean_dec_ref(v___y_1026_);
lean_dec(v___y_1025_);
lean_dec(v___y_1024_);
lean_dec_ref(v___y_1023_);
lean_dec(v___y_1022_);
lean_dec(v___y_1021_);
lean_dec_ref(v___y_1020_);
lean_dec_ref(v_x_1019_);
return v_res_1035_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4(lean_object* v_oldTraces_1036_, lean_object* v_data_1037_, lean_object* v_ref_1038_, lean_object* v_msg_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4___redArg(v_oldTraces_1036_, v_data_1037_, v_ref_1038_, v_msg_1039_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4___boxed(lean_object** _args){
lean_object* v_oldTraces_1057_ = _args[0];
lean_object* v_data_1058_ = _args[1];
lean_object* v_ref_1059_ = _args[2];
lean_object* v_msg_1060_ = _args[3];
lean_object* v___y_1061_ = _args[4];
lean_object* v___y_1062_ = _args[5];
lean_object* v___y_1063_ = _args[6];
lean_object* v___y_1064_ = _args[7];
lean_object* v___y_1065_ = _args[8];
lean_object* v___y_1066_ = _args[9];
lean_object* v___y_1067_ = _args[10];
lean_object* v___y_1068_ = _args[11];
lean_object* v___y_1069_ = _args[12];
lean_object* v___y_1070_ = _args[13];
lean_object* v___y_1071_ = _args[14];
lean_object* v___y_1072_ = _args[15];
lean_object* v___y_1073_ = _args[16];
lean_object* v___y_1074_ = _args[17];
lean_object* v___y_1075_ = _args[18];
_start:
{
lean_object* v_res_1076_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4(v_oldTraces_1057_, v_data_1058_, v_ref_1059_, v_msg_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_, v___y_1074_);
v_res_1076_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1076_, 0, _res.v0);
}
lean_dec(v___y_1074_);
lean_dec_ref(v___y_1073_);
lean_dec(v___y_1072_);
lean_dec_ref(v___y_1071_);
lean_dec(v___y_1070_);
lean_dec_ref(v___y_1069_);
lean_dec(v___y_1068_);
lean_dec_ref(v___y_1067_);
lean_dec(v___y_1066_);
lean_dec(v___y_1065_);
lean_dec_ref(v___y_1064_);
lean_dec(v___y_1063_);
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
return v_res_1076_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0(lean_object* v_x_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_){
_start:
{
lean_object* v___x_1098_; uint8_t v_tag_1099_; 
v___x_1098_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0___closed__2));
v_tag_1099_ = 0;
struct lean_results_1 _res = {v___x_1098_, v_tag_1099_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0___boxed(lean_object* v_x_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_){
_start:
{
lean_object* v_res_1116_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__0(v_x_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_);
v_res_1116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1116_, 0, _res.v0);
}
lean_dec(v___y_1114_);
lean_dec_ref(v___y_1113_);
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
lean_dec(v___y_1110_);
lean_dec_ref(v___y_1109_);
lean_dec(v___y_1108_);
lean_dec_ref(v___y_1107_);
lean_dec(v___y_1106_);
lean_dec(v___y_1105_);
lean_dec_ref(v___y_1104_);
lean_dec(v___y_1103_);
lean_dec(v___y_1102_);
lean_dec_ref(v___y_1101_);
lean_dec_ref(v_x_1100_);
return v_res_1116_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__1(lean_object* v_a_1117_, lean_object* v_____r_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_){
_start:
{
lean_object* v___y_1134_; uint8_t v___y_1135_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel(v_a_1117_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_);
v___y_1134_ = _res.v0;
v___y_1135_ = _res.v1;
}
if (v___y_1135_ == 0)
{
lean_object* v___y_1136_; uint8_t v___y_1137_; 
lean_dec(v___y_1134_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray(v_a_1117_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_);
v___y_1136_ = _res.v0;
v___y_1137_ = _res.v1;
}
if (v___y_1137_ == 0)
{
lean_object* v___y_1138_; uint8_t v___y_1139_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTheories(v___y_1136_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_);
v___y_1138_ = _res.v0;
v___y_1139_ = _res.v1;
}
if (v___y_1139_ == 0)
{
lean_object* v___x_1140_; uint8_t v_tag_1141_; 
lean_dec(v___y_1138_);
v___x_1140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1140_, 0, v_a_1117_);
v_tag_1141_ = 0;
struct lean_results_1 _res = {v___x_1140_, v_tag_1141_};
return _res;
}
else
{
uint8_t v_tag_1142_; 
lean_dec_ref(v_a_1117_);
v_tag_1142_ = 1;
struct lean_results_1 _res = {v___y_1138_, v_tag_1142_};
return _res;
}
}
else
{
uint8_t v_tag_1143_; 
lean_dec_ref(v_a_1117_);
v_tag_1143_ = 1;
struct lean_results_1 _res = {v___y_1136_, v_tag_1143_};
return _res;
}
}
else
{
uint8_t v_tag_1144_; 
lean_dec_ref(v_a_1117_);
v_tag_1144_ = 1;
struct lean_results_1 _res = {v___y_1134_, v_tag_1144_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__1___boxed(lean_object** _args){
lean_object* v_a_1145_ = _args[0];
lean_object* v_____r_1146_ = _args[1];
lean_object* v___y_1147_ = _args[2];
lean_object* v___y_1148_ = _args[3];
lean_object* v___y_1149_ = _args[4];
lean_object* v___y_1150_ = _args[5];
lean_object* v___y_1151_ = _args[6];
lean_object* v___y_1152_ = _args[7];
lean_object* v___y_1153_ = _args[8];
lean_object* v___y_1154_ = _args[9];
lean_object* v___y_1155_ = _args[10];
lean_object* v___y_1156_ = _args[11];
lean_object* v___y_1157_ = _args[12];
lean_object* v___y_1158_ = _args[13];
lean_object* v___y_1159_ = _args[14];
lean_object* v___y_1160_ = _args[15];
lean_object* v___y_1161_ = _args[16];
_start:
{
lean_object* v_res_1162_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__1(v_a_1145_, v_____r_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_);
v_res_1162_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1162_, 0, _res.v0);
}
lean_dec(v___y_1160_);
lean_dec_ref(v___y_1159_);
lean_dec(v___y_1158_);
lean_dec_ref(v___y_1157_);
lean_dec(v___y_1156_);
lean_dec_ref(v___y_1155_);
lean_dec(v___y_1154_);
lean_dec_ref(v___y_1153_);
lean_dec(v___y_1152_);
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v___y_1149_);
lean_dec(v___y_1148_);
lean_dec_ref(v___y_1147_);
return v_res_1162_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__0___redArg(lean_object* v_xs_1163_, lean_object* v_ys_1164_, lean_object* v_x_1165_){
_start:
{
lean_object* v_zero_1166_; uint8_t v_isZero_1167_; 
v_zero_1166_ = lean_unsigned_to_nat(0u);
v_isZero_1167_ = lean_nat_dec_eq(v_x_1165_, v_zero_1166_);
if (v_isZero_1167_ == 1)
{
lean_dec(v_x_1165_);
return v_isZero_1167_;
}
else
{
lean_object* v_one_1168_; lean_object* v_n_1169_; lean_object* v___x_1170_; lean_object* v_fst_1171_; lean_object* v_snd_1172_; lean_object* v___x_1173_; lean_object* v_fst_1174_; lean_object* v_snd_1175_; uint8_t v___x_1176_; 
v_one_1168_ = lean_unsigned_to_nat(1u);
v_n_1169_ = lean_nat_sub(v_x_1165_, v_one_1168_);
lean_dec(v_x_1165_);
v___x_1170_ = lean_array_fget_borrowed(v_xs_1163_, v_n_1169_);
v_fst_1171_ = lean_ctor_get(v___x_1170_, 0);
v_snd_1172_ = lean_ctor_get(v___x_1170_, 1);
v___x_1173_ = lean_array_fget_borrowed(v_ys_1164_, v_n_1169_);
v_fst_1174_ = lean_ctor_get(v___x_1173_, 0);
v_snd_1175_ = lean_ctor_get(v___x_1173_, 1);
v___x_1176_ = lean_expr_eqv(v_fst_1171_, v_fst_1174_);
if (v___x_1176_ == 0)
{
lean_dec(v_n_1169_);
return v___x_1176_;
}
else
{
lean_object* v_fst_1177_; lean_object* v_snd_1178_; lean_object* v_fst_1179_; lean_object* v_snd_1180_; uint8_t v___x_1184_; 
v_fst_1177_ = lean_ctor_get(v_snd_1172_, 0);
v_snd_1178_ = lean_ctor_get(v_snd_1172_, 1);
v_fst_1179_ = lean_ctor_get(v_snd_1175_, 0);
v_snd_1180_ = lean_ctor_get(v_snd_1175_, 1);
v___x_1184_ = lean_unbox(v_fst_1179_);
if (v___x_1184_ == 0)
{
uint8_t v___x_1185_; 
v___x_1185_ = lean_unbox(v_fst_1177_);
if (v___x_1185_ == 0)
{
goto v___jp_1181_;
}
else
{
uint8_t v___x_1186_; 
lean_dec(v_n_1169_);
v___x_1186_ = lean_unbox(v_fst_1179_);
return v___x_1186_;
}
}
else
{
uint8_t v___x_1187_; 
v___x_1187_ = lean_unbox(v_fst_1177_);
if (v___x_1187_ == 0)
{
uint8_t v___x_1188_; 
lean_dec(v_n_1169_);
v___x_1188_ = lean_unbox(v_fst_1177_);
return v___x_1188_;
}
else
{
goto v___jp_1181_;
}
}
v___jp_1181_:
{
uint8_t v___x_1182_; 
v___x_1182_ = l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec_decEq(v_snd_1178_, v_snd_1180_);
if (v___x_1182_ == 0)
{
lean_dec(v_n_1169_);
return v___x_1182_;
}
else
{
v_x_1165_ = v_n_1169_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__0___redArg___boxed(lean_object* v_xs_1189_, lean_object* v_ys_1190_, lean_object* v_x_1191_){
_start:
{
uint8_t v_res_1192_; lean_object* v_r_1193_; 
v_res_1192_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__0___redArg(v_xs_1189_, v_ys_1190_, v_x_1191_);
lean_dec_ref(v_ys_1190_);
lean_dec_ref(v_xs_1189_);
v_r_1193_ = lean_box(v_res_1192_);
return v_r_1193_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__1_spec__1(lean_object* v_e_1194_){
_start:
{
if (lean_ptr_tag(v_e_1194_) == 0)
{
uint8_t v___x_1195_; 
v___x_1195_ = 2;
return v___x_1195_;
}
else
{
uint8_t v___x_1196_; 
v___x_1196_ = 0;
return v___x_1196_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__1_spec__1___boxed(lean_object* v_e_1197_){
_start:
{
uint8_t v_res_1198_; lean_object* v_r_1199_; 
v_res_1198_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__1_spec__1(v_e_1197_);
lean_dec_ref(v_e_1197_);
v_r_1199_ = lean_box(v_res_1198_);
return v_r_1199_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__1(lean_object* v_cls_1200_, uint8_t v_collapsed_1201_, lean_object* v_tag_1202_, lean_object* v_opts_1203_, uint8_t v_clsEnabled_1204_, lean_object* v_oldTraces_1205_, lean_object* v_msg_1206_, lean_object* v_resStartStop_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_){
_start:
{
lean_object* v_fst_1223_; lean_object* v_snd_1224_; lean_object* v___y_1226_; lean_object* v___y_1227_; lean_object* v_data_1228_; lean_object* v_fst_1234_; lean_object* v_snd_1235_; lean_object* v___x_1236_; uint8_t v___x_1237_; lean_object* v___y_1239_; lean_object* v_a_1240_; uint8_t v___y_1255_; double v___y_1288_; 
v_fst_1223_ = lean_ctor_get(v_resStartStop_1207_, 0);
lean_inc(v_fst_1223_);
v_snd_1224_ = lean_ctor_get(v_resStartStop_1207_, 1);
lean_inc(v_snd_1224_);
lean_dec_ref(v_resStartStop_1207_);
v_fst_1234_ = lean_ctor_get(v_snd_1224_, 0);
lean_inc(v_fst_1234_);
v_snd_1235_ = lean_ctor_get(v_snd_1224_, 1);
lean_inc(v_snd_1235_);
lean_dec(v_snd_1224_);
v___x_1236_ = l_Lean_trace_profiler;
v___x_1237_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__3(v_opts_1203_, v___x_1236_);
if (v___x_1237_ == 0)
{
v___y_1255_ = v___x_1237_;
goto v___jp_1254_;
}
else
{
lean_object* v___x_1293_; uint8_t v___x_1294_; 
v___x_1293_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1294_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__3(v_opts_1203_, v___x_1293_);
if (v___x_1294_ == 0)
{
lean_object* v___x_1295_; lean_object* v___x_1296_; double v___x_1297_; double v___x_1298_; double v___x_1299_; 
v___x_1295_ = l_Lean_trace_profiler_threshold;
v___x_1296_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__7(v_opts_1203_, v___x_1295_);
v___x_1297_ = lean_float_of_nat(v___x_1296_);
lean_dec(v___x_1296_);
v___x_1298_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1299_ = lean_float_div(v___x_1297_, v___x_1298_);
v___y_1288_ = v___x_1299_;
goto v___jp_1287_;
}
else
{
lean_object* v___x_1300_; lean_object* v___x_1301_; double v___x_1302_; 
v___x_1300_ = l_Lean_trace_profiler_threshold;
v___x_1301_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__7(v_opts_1203_, v___x_1300_);
v___x_1302_ = lean_float_of_nat(v___x_1301_);
lean_dec(v___x_1301_);
v___y_1288_ = v___x_1302_;
goto v___jp_1287_;
}
}
v___jp_1225_:
{
lean_object* v___y_1229_; uint8_t v___y_1230_; 
lean_inc(v___y_1227_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__4___redArg(v_oldTraces_1205_, v_data_1228_, v___y_1227_, v___y_1226_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_);
v___y_1229_ = _res.v0;
v___y_1230_ = _res.v1;
}
if (v___y_1230_ == 0)
{
lean_object* v___y_1231_; uint8_t v___y_1232_; 
lean_dec(v___y_1229_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__5___redArg(v_fst_1223_);
v___y_1231_ = _res.v0;
v___y_1232_ = _res.v1;
}
lean_dec(v_fst_1223_);
struct lean_results_1 _res = {v___y_1231_, v___y_1232_};
return _res;
}
else
{
uint8_t v_tag_1233_; 
lean_dec(v_fst_1223_);
v_tag_1233_ = 1;
struct lean_results_1 _res = {v___y_1229_, v_tag_1233_};
return _res;
}
}
v___jp_1238_:
{
uint8_t v_result_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; double v___x_1244_; lean_object* v_data_1245_; 
v_result_1241_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__1_spec__1(v_fst_1223_);
v___x_1242_ = lean_box(v_result_1241_);
v___x_1243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1243_, 0, v___x_1242_);
v___x_1244_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1202_);
lean_inc_ref(v___x_1243_);
lean_inc(v_cls_1200_);
v_data_1245_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1245_, 0, v_cls_1200_);
lean_ctor_set(v_data_1245_, 1, v___x_1243_);
lean_ctor_set(v_data_1245_, 2, v_tag_1202_);
lean_ctor_set_float(v_data_1245_, sizeof(void*)*3, v___x_1244_);
lean_ctor_set_float(v_data_1245_, sizeof(void*)*3 + 8, v___x_1244_);
lean_ctor_set_uint8(v_data_1245_, sizeof(void*)*3 + 16, v_collapsed_1201_);
if (v___x_1237_ == 0)
{
lean_dec_ref_known(v___x_1243_, 1);
lean_dec(v_snd_1235_);
lean_dec(v_fst_1234_);
lean_dec_ref(v_tag_1202_);
lean_dec(v_cls_1200_);
v___y_1226_ = v_a_1240_;
v___y_1227_ = v___y_1239_;
v_data_1228_ = v_data_1245_;
goto v___jp_1225_;
}
else
{
lean_object* v_data_1246_; double v___x_1247_; double v___x_1248_; 
lean_dec_ref_known(v_data_1245_, 3);
v_data_1246_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1246_, 0, v_cls_1200_);
lean_ctor_set(v_data_1246_, 1, v___x_1243_);
lean_ctor_set(v_data_1246_, 2, v_tag_1202_);
v___x_1247_ = lean_unbox_float(v_fst_1234_);
lean_dec(v_fst_1234_);
lean_ctor_set_float(v_data_1246_, sizeof(void*)*3, v___x_1247_);
v___x_1248_ = lean_unbox_float(v_snd_1235_);
lean_dec(v_snd_1235_);
lean_ctor_set_float(v_data_1246_, sizeof(void*)*3 + 8, v___x_1248_);
lean_ctor_set_uint8(v_data_1246_, sizeof(void*)*3 + 16, v_collapsed_1201_);
v___y_1226_ = v_a_1240_;
v___y_1227_ = v___y_1239_;
v_data_1228_ = v_data_1246_;
goto v___jp_1225_;
}
}
v___jp_1249_:
{
lean_object* v_ref_1250_; lean_object* v___x_1251_; 
v_ref_1250_ = lean_ctor_get(v___y_1220_, 2);
lean_inc(v___y_1221_);
lean_inc_ref(v___y_1220_);
lean_inc(v___y_1219_);
lean_inc_ref(v___y_1218_);
lean_inc(v___y_1217_);
lean_inc_ref(v___y_1216_);
lean_inc(v___y_1215_);
lean_inc_ref(v___y_1214_);
lean_inc(v___y_1213_);
lean_inc(v___y_1212_);
lean_inc_ref(v___y_1211_);
lean_inc(v___y_1210_);
lean_inc(v___y_1209_);
lean_inc_ref(v___y_1208_);
lean_inc(v_fst_1223_);
v___x_1251_ = lean_apply_16(v_msg_1206_, v_fst_1223_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_, lean_box(0));
if (lean_ptr_tag(v___x_1251_) == 0)
{
lean_object* v_a_1252_; 
v_a_1252_ = lean_ctor_get(v___x_1251_, 0);
lean_inc(v_a_1252_);
lean_dec_ref_known(v___x_1251_, 1);
v___y_1239_ = v_ref_1250_;
v_a_1240_ = v_a_1252_;
goto v___jp_1238_;
}
else
{
lean_object* v___x_1253_; 
lean_dec_ref_known(v___x_1251_, 1);
v___x_1253_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4___closed__1);
v___y_1239_ = v_ref_1250_;
v_a_1240_ = v___x_1253_;
goto v___jp_1238_;
}
}
v___jp_1254_:
{
if (v_clsEnabled_1204_ == 0)
{
if (v___y_1255_ == 0)
{
lean_object* v___x_1256_; lean_object* v_traceState_1257_; lean_object* v_env_1258_; lean_object* v_nextMacroScope_1259_; lean_object* v_ngen_1260_; lean_object* v_auxDeclNGen_1261_; lean_object* v_cache_1262_; lean_object* v_recordedDeps_1263_; lean_object* v_messages_1264_; lean_object* v_infoState_1265_; lean_object* v_snapshotTasks_1266_; lean_object* v___x_1268_; uint8_t v_isShared_1269_; uint8_t v_isSharedCheck_1286_; 
lean_dec(v_snd_1235_);
lean_dec(v_fst_1234_);
lean_dec_ref(v_msg_1206_);
lean_dec_ref(v_tag_1202_);
lean_dec(v_cls_1200_);
v___x_1256_ = lean_st_ref_take(v___y_1221_);
v_traceState_1257_ = lean_ctor_get(v___x_1256_, 4);
v_env_1258_ = lean_ctor_get(v___x_1256_, 0);
v_nextMacroScope_1259_ = lean_ctor_get(v___x_1256_, 1);
v_ngen_1260_ = lean_ctor_get(v___x_1256_, 2);
v_auxDeclNGen_1261_ = lean_ctor_get(v___x_1256_, 3);
v_cache_1262_ = lean_ctor_get(v___x_1256_, 5);
v_recordedDeps_1263_ = lean_ctor_get(v___x_1256_, 6);
v_messages_1264_ = lean_ctor_get(v___x_1256_, 7);
v_infoState_1265_ = lean_ctor_get(v___x_1256_, 8);
v_snapshotTasks_1266_ = lean_ctor_get(v___x_1256_, 9);
v_isSharedCheck_1286_ = !lean_is_exclusive(v___x_1256_);
if (v_isSharedCheck_1286_ == 0)
{
v___x_1268_ = v___x_1256_;
v_isShared_1269_ = v_isSharedCheck_1286_;
goto v_resetjp_1267_;
}
else
{
lean_inc(v_snapshotTasks_1266_);
lean_inc(v_infoState_1265_);
lean_inc(v_messages_1264_);
lean_inc(v_recordedDeps_1263_);
lean_inc(v_cache_1262_);
lean_inc(v_traceState_1257_);
lean_inc(v_auxDeclNGen_1261_);
lean_inc(v_ngen_1260_);
lean_inc(v_nextMacroScope_1259_);
lean_inc(v_env_1258_);
lean_dec(v___x_1256_);
v___x_1268_ = lean_box(0);
v_isShared_1269_ = v_isSharedCheck_1286_;
goto v_resetjp_1267_;
}
v_resetjp_1267_:
{
uint64_t v_tid_1270_; lean_object* v_traces_1271_; lean_object* v___x_1273_; uint8_t v_isShared_1274_; uint8_t v_isSharedCheck_1285_; 
v_tid_1270_ = lean_ctor_get_uint64(v_traceState_1257_, sizeof(void*)*1);
v_traces_1271_ = lean_ctor_get(v_traceState_1257_, 0);
v_isSharedCheck_1285_ = !lean_is_exclusive(v_traceState_1257_);
if (v_isSharedCheck_1285_ == 0)
{
v___x_1273_ = v_traceState_1257_;
v_isShared_1274_ = v_isSharedCheck_1285_;
goto v_resetjp_1272_;
}
else
{
lean_inc(v_traces_1271_);
lean_dec(v_traceState_1257_);
v___x_1273_ = lean_box(0);
v_isShared_1274_ = v_isSharedCheck_1285_;
goto v_resetjp_1272_;
}
v_resetjp_1272_:
{
lean_object* v___x_1275_; lean_object* v___x_1277_; 
v___x_1275_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1205_, v_traces_1271_);
lean_dec_ref(v_traces_1271_);
if (v_isShared_1274_ == 0)
{
lean_ctor_set(v___x_1273_, 0, v___x_1275_);
v___x_1277_ = v___x_1273_;
goto v_reusejp_1276_;
}
else
{
lean_object* v_reuseFailAlloc_1284_; 
v_reuseFailAlloc_1284_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1284_, 0, v___x_1275_);
lean_ctor_set_uint64(v_reuseFailAlloc_1284_, sizeof(void*)*1, v_tid_1270_);
v___x_1277_ = v_reuseFailAlloc_1284_;
goto v_reusejp_1276_;
}
v_reusejp_1276_:
{
lean_object* v___x_1279_; 
if (v_isShared_1269_ == 0)
{
lean_ctor_set(v___x_1268_, 4, v___x_1277_);
v___x_1279_ = v___x_1268_;
goto v_reusejp_1278_;
}
else
{
lean_object* v_reuseFailAlloc_1283_; 
v_reuseFailAlloc_1283_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1283_, 0, v_env_1258_);
lean_ctor_set(v_reuseFailAlloc_1283_, 1, v_nextMacroScope_1259_);
lean_ctor_set(v_reuseFailAlloc_1283_, 2, v_ngen_1260_);
lean_ctor_set(v_reuseFailAlloc_1283_, 3, v_auxDeclNGen_1261_);
lean_ctor_set(v_reuseFailAlloc_1283_, 4, v___x_1277_);
lean_ctor_set(v_reuseFailAlloc_1283_, 5, v_cache_1262_);
lean_ctor_set(v_reuseFailAlloc_1283_, 6, v_recordedDeps_1263_);
lean_ctor_set(v_reuseFailAlloc_1283_, 7, v_messages_1264_);
lean_ctor_set(v_reuseFailAlloc_1283_, 8, v_infoState_1265_);
lean_ctor_set(v_reuseFailAlloc_1283_, 9, v_snapshotTasks_1266_);
v___x_1279_ = v_reuseFailAlloc_1283_;
goto v_reusejp_1278_;
}
v_reusejp_1278_:
{
lean_object* v___x_1280_; lean_object* v___y_1281_; uint8_t v___y_1282_; 
v___x_1280_ = lean_st_ref_put(v___y_1221_, v___x_1279_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__4_spec__5___redArg(v_fst_1223_);
v___y_1281_ = _res.v0;
v___y_1282_ = _res.v1;
}
lean_dec(v_fst_1223_);
struct lean_results_1 _res = {v___y_1281_, v___y_1282_};
return _res;
}
}
}
}
}
else
{
goto v___jp_1249_;
}
}
else
{
goto v___jp_1249_;
}
}
v___jp_1287_:
{
double v___x_1289_; double v___x_1290_; double v___x_1291_; uint8_t v___x_1292_; 
v___x_1289_ = lean_unbox_float(v_snd_1235_);
v___x_1290_ = lean_unbox_float(v_fst_1234_);
v___x_1291_ = lean_float_sub(v___x_1289_, v___x_1290_);
v___x_1292_ = lean_float_decLt(v___y_1288_, v___x_1291_);
v___y_1255_ = v___x_1292_;
goto v___jp_1254_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__1___boxed(lean_object** _args){
lean_object* v_cls_1303_ = _args[0];
lean_object* v_collapsed_1304_ = _args[1];
lean_object* v_tag_1305_ = _args[2];
lean_object* v_opts_1306_ = _args[3];
lean_object* v_clsEnabled_1307_ = _args[4];
lean_object* v_oldTraces_1308_ = _args[5];
lean_object* v_msg_1309_ = _args[6];
lean_object* v_resStartStop_1310_ = _args[7];
lean_object* v___y_1311_ = _args[8];
lean_object* v___y_1312_ = _args[9];
lean_object* v___y_1313_ = _args[10];
lean_object* v___y_1314_ = _args[11];
lean_object* v___y_1315_ = _args[12];
lean_object* v___y_1316_ = _args[13];
lean_object* v___y_1317_ = _args[14];
lean_object* v___y_1318_ = _args[15];
lean_object* v___y_1319_ = _args[16];
lean_object* v___y_1320_ = _args[17];
lean_object* v___y_1321_ = _args[18];
lean_object* v___y_1322_ = _args[19];
lean_object* v___y_1323_ = _args[20];
lean_object* v___y_1324_ = _args[21];
lean_object* v___y_1325_ = _args[22];
_start:
{
uint8_t v_collapsed_boxed_1326_; uint8_t v_clsEnabled_boxed_1327_; lean_object* v_res_1328_; 
v_collapsed_boxed_1326_ = lean_unbox(v_collapsed_1304_);
v_clsEnabled_boxed_1327_ = lean_unbox(v_clsEnabled_1307_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__1(v_cls_1303_, v_collapsed_boxed_1326_, v_tag_1305_, v_opts_1306_, v_clsEnabled_boxed_1327_, v_oldTraces_1308_, v_msg_1309_, v_resStartStop_1310_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_);
v_res_1328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1328_, 0, _res.v0);
}
lean_dec(v___y_1324_);
lean_dec_ref(v___y_1323_);
lean_dec(v___y_1322_);
lean_dec_ref(v___y_1321_);
lean_dec(v___y_1320_);
lean_dec_ref(v___y_1319_);
lean_dec(v___y_1318_);
lean_dec_ref(v___y_1317_);
lean_dec(v___y_1316_);
lean_dec(v___y_1315_);
lean_dec_ref(v___y_1314_);
lean_dec(v___y_1313_);
lean_dec(v___y_1312_);
lean_dec_ref(v___y_1311_);
lean_dec_ref(v_opts_1306_);
return v_res_1328_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__1(void){
_start:
{
lean_object* v___x_1330_; lean_object* v___x_1331_; 
v___x_1330_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__0));
v___x_1331_ = l_Lean_stringToMessageData(v___x_1330_);
return v___x_1331_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep(lean_object* v_lastCex_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_){
_start:
{
lean_object* v___y_1350_; lean_object* v___y_1351_; lean_object* v___y_1352_; lean_object* v___y_1353_; lean_object* v___y_1354_; lean_object* v___y_1355_; lean_object* v___y_1356_; lean_object* v___y_1357_; lean_object* v___y_1358_; lean_object* v___y_1359_; lean_object* v___y_1360_; lean_object* v___y_1361_; lean_object* v___y_1362_; lean_object* v___y_1363_; lean_object* v___y_1364_; lean_object* v___y_1377_; lean_object* v___y_1378_; lean_object* v___y_1379_; lean_object* v___y_1380_; lean_object* v___y_1381_; lean_object* v___y_1382_; lean_object* v___y_1383_; lean_object* v___y_1384_; lean_object* v___y_1385_; lean_object* v___y_1386_; lean_object* v___y_1387_; lean_object* v___y_1388_; lean_object* v___y_1389_; lean_object* v___y_1390_; lean_object* v_toCold_1416_; lean_object* v_options_1417_; uint8_t v_hasTrace_1418_; 
v_toCold_1416_ = lean_ctor_get(v_a_1346_, 0);
v_options_1417_ = lean_ctor_get(v_toCold_1416_, 2);
v_hasTrace_1418_ = lean_ctor_get_uint8(v_options_1417_, sizeof(void*)*1);
if (v_hasTrace_1418_ == 0)
{
lean_object* v___y_1419_; uint8_t v___y_1420_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination(v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_);
v___y_1419_ = _res.v0;
v___y_1420_ = _res.v1;
}
if (v___y_1420_ == 0)
{
lean_dec(v___y_1419_);
v___y_1377_ = v_a_1334_;
v___y_1378_ = v_a_1335_;
v___y_1379_ = v_a_1336_;
v___y_1380_ = v_a_1337_;
v___y_1381_ = v_a_1338_;
v___y_1382_ = v_a_1339_;
v___y_1383_ = v_a_1340_;
v___y_1384_ = v_a_1341_;
v___y_1385_ = v_a_1342_;
v___y_1386_ = v_a_1343_;
v___y_1387_ = v_a_1344_;
v___y_1388_ = v_a_1345_;
v___y_1389_ = v_a_1346_;
v___y_1390_ = v_a_1347_;
goto v___jp_1376_;
}
else
{
uint8_t v_tag_1421_; 
v_tag_1421_ = 1;
struct lean_results_1 _res = {v___y_1419_, v_tag_1421_};
return _res;
}
}
else
{
lean_object* v_inheritedTraceOptions_1422_; lean_object* v___f_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; uint8_t v___x_1427_; lean_object* v___y_1429_; lean_object* v___y_1430_; lean_object* v_a_1431_; lean_object* v___y_1442_; lean_object* v___y_1443_; lean_object* v_a_1444_; lean_object* v___y_1447_; lean_object* v___y_1448_; lean_object* v_a_1449_; lean_object* v___y_1452_; lean_object* v___y_1453_; lean_object* v___y_1454_; lean_object* v___y_1458_; lean_object* v___y_1459_; lean_object* v___y_1460_; lean_object* v___y_1464_; lean_object* v___y_1465_; lean_object* v_a_1466_; lean_object* v___y_1480_; lean_object* v___y_1481_; lean_object* v_a_1482_; lean_object* v___y_1485_; lean_object* v___y_1486_; lean_object* v_a_1487_; lean_object* v___y_1490_; lean_object* v___y_1491_; lean_object* v___y_1492_; lean_object* v___y_1496_; lean_object* v___y_1497_; lean_object* v___y_1498_; 
v_inheritedTraceOptions_1422_ = lean_ctor_get(v_toCold_1416_, 11);
v___f_1423_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__2));
v___x_1424_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__3));
v___x_1425_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__0___redArg___closed__0));
v___x_1426_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__1___closed__6);
v___x_1427_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1422_, v_options_1417_, v___x_1426_);
if (v___x_1427_ == 0)
{
lean_object* v___x_1556_; uint8_t v___x_1557_; 
v___x_1556_ = l_Lean_trace_profiler;
v___x_1557_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__3(v_options_1417_, v___x_1556_);
if (v___x_1557_ == 0)
{
lean_object* v___y_1558_; uint8_t v___y_1559_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination(v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_);
v___y_1558_ = _res.v0;
v___y_1559_ = _res.v1;
}
if (v___y_1559_ == 0)
{
lean_dec(v___y_1558_);
v___y_1377_ = v_a_1334_;
v___y_1378_ = v_a_1335_;
v___y_1379_ = v_a_1336_;
v___y_1380_ = v_a_1337_;
v___y_1381_ = v_a_1338_;
v___y_1382_ = v_a_1339_;
v___y_1383_ = v_a_1340_;
v___y_1384_ = v_a_1341_;
v___y_1385_ = v_a_1342_;
v___y_1386_ = v_a_1343_;
v___y_1387_ = v_a_1344_;
v___y_1388_ = v_a_1345_;
v___y_1389_ = v_a_1346_;
v___y_1390_ = v_a_1347_;
goto v___jp_1376_;
}
else
{
uint8_t v_tag_1560_; 
v_tag_1560_ = 1;
struct lean_results_1 _res = {v___y_1558_, v_tag_1560_};
return _res;
}
}
else
{
goto v___jp_1501_;
}
}
else
{
goto v___jp_1501_;
}
v___jp_1428_:
{
lean_object* v___x_1432_; double v___x_1433_; double v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; 
v___x_1432_ = lean_io_get_num_heartbeats();
v___x_1433_ = lean_float_of_nat(v___y_1430_);
lean_dec(v___y_1430_);
v___x_1434_ = lean_float_of_nat(v___x_1432_);
lean_dec(v___x_1432_);
v___x_1435_ = lean_box_float(v___x_1433_);
v___x_1436_ = lean_box_float(v___x_1434_);
v___x_1437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1437_, 0, v___x_1435_);
lean_ctor_set(v___x_1437_, 1, v___x_1436_);
v___x_1438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1438_, 0, v_a_1431_);
lean_ctor_set(v___x_1438_, 1, v___x_1437_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__1(v___x_1424_, v_hasTrace_1418_, v___x_1425_, v_options_1417_, v___x_1427_, v___y_1429_, v___f_1423_, v___x_1438_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_);
}
v___jp_1441_:
{
lean_object* v___x_1445_; 
v___x_1445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1445_, 0, v_a_1444_);
v___y_1429_ = v___y_1443_;
v___y_1430_ = v___y_1442_;
v_a_1431_ = v___x_1445_;
goto v___jp_1428_;
}
v___jp_1446_:
{
lean_object* v___x_1450_; 
v___x_1450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1450_, 0, v_a_1449_);
v___y_1429_ = v___y_1448_;
v___y_1430_ = v___y_1447_;
v_a_1431_ = v___x_1450_;
goto v___jp_1428_;
}
v___jp_1451_:
{
if (lean_ptr_tag(v___y_1454_) == 0)
{
lean_object* v_a_1455_; 
v_a_1455_ = lean_ctor_get(v___y_1454_, 0);
lean_inc(v_a_1455_);
lean_dec_ref_known(v___y_1454_, 1);
v___y_1447_ = v___y_1453_;
v___y_1448_ = v___y_1452_;
v_a_1449_ = v_a_1455_;
goto v___jp_1446_;
}
else
{
lean_object* v_a_1456_; 
v_a_1456_ = lean_ctor_get(v___y_1454_, 0);
lean_inc(v_a_1456_);
lean_dec_ref_known(v___y_1454_, 1);
v___y_1442_ = v___y_1453_;
v___y_1443_ = v___y_1452_;
v_a_1444_ = v_a_1456_;
goto v___jp_1441_;
}
}
v___jp_1457_:
{
lean_object* v___x_1461_; lean_object* v___x_1462_; 
v___x_1461_ = lean_box(0);
lean_inc(v_a_1347_);
lean_inc_ref(v_a_1346_);
lean_inc(v_a_1345_);
lean_inc_ref(v_a_1344_);
lean_inc(v_a_1343_);
lean_inc_ref(v_a_1342_);
lean_inc(v_a_1341_);
lean_inc_ref(v_a_1340_);
lean_inc(v_a_1339_);
lean_inc(v_a_1338_);
lean_inc_ref(v_a_1337_);
lean_inc(v_a_1336_);
lean_inc(v_a_1335_);
lean_inc_ref(v_a_1334_);
v___x_1462_ = lean_apply_16(v___y_1460_, v___x_1461_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_, lean_box(0));
v___y_1452_ = v___y_1459_;
v___y_1453_ = v___y_1458_;
v___y_1454_ = v___x_1462_;
goto v___jp_1451_;
}
v___jp_1463_:
{
lean_object* v___x_1467_; double v___x_1468_; double v___x_1469_; double v___x_1470_; double v___x_1471_; double v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; 
v___x_1467_ = lean_io_mono_nanos_now();
v___x_1468_ = lean_float_of_nat(v___y_1464_);
lean_dec(v___y_1464_);
v___x_1469_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1470_ = lean_float_div(v___x_1468_, v___x_1469_);
v___x_1471_ = lean_float_of_nat(v___x_1467_);
lean_dec(v___x_1467_);
v___x_1472_ = lean_float_div(v___x_1471_, v___x_1469_);
v___x_1473_ = lean_box_float(v___x_1470_);
v___x_1474_ = lean_box_float(v___x_1472_);
v___x_1475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1475_, 0, v___x_1473_);
lean_ctor_set(v___x_1475_, 1, v___x_1474_);
v___x_1476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1476_, 0, v_a_1466_);
lean_ctor_set(v___x_1476_, 1, v___x_1475_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__1(v___x_1424_, v_hasTrace_1418_, v___x_1425_, v_options_1417_, v___x_1427_, v___y_1465_, v___f_1423_, v___x_1476_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_);
}
v___jp_1479_:
{
lean_object* v___x_1483_; 
v___x_1483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1483_, 0, v_a_1482_);
v___y_1464_ = v___y_1480_;
v___y_1465_ = v___y_1481_;
v_a_1466_ = v___x_1483_;
goto v___jp_1463_;
}
v___jp_1484_:
{
lean_object* v___x_1488_; 
v___x_1488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1488_, 0, v_a_1487_);
v___y_1464_ = v___y_1485_;
v___y_1465_ = v___y_1486_;
v_a_1466_ = v___x_1488_;
goto v___jp_1463_;
}
v___jp_1489_:
{
if (lean_ptr_tag(v___y_1492_) == 0)
{
lean_object* v_a_1493_; 
v_a_1493_ = lean_ctor_get(v___y_1492_, 0);
lean_inc(v_a_1493_);
lean_dec_ref_known(v___y_1492_, 1);
v___y_1480_ = v___y_1490_;
v___y_1481_ = v___y_1491_;
v_a_1482_ = v_a_1493_;
goto v___jp_1479_;
}
else
{
lean_object* v_a_1494_; 
v_a_1494_ = lean_ctor_get(v___y_1492_, 0);
lean_inc(v_a_1494_);
lean_dec_ref_known(v___y_1492_, 1);
v___y_1485_ = v___y_1490_;
v___y_1486_ = v___y_1491_;
v_a_1487_ = v_a_1494_;
goto v___jp_1484_;
}
}
v___jp_1495_:
{
lean_object* v___x_1499_; lean_object* v___x_1500_; 
v___x_1499_ = lean_box(0);
lean_inc(v_a_1347_);
lean_inc_ref(v_a_1346_);
lean_inc(v_a_1345_);
lean_inc_ref(v_a_1344_);
lean_inc(v_a_1343_);
lean_inc_ref(v_a_1342_);
lean_inc(v_a_1341_);
lean_inc_ref(v_a_1340_);
lean_inc(v_a_1339_);
lean_inc(v_a_1338_);
lean_inc_ref(v_a_1337_);
lean_inc(v_a_1336_);
lean_inc(v_a_1335_);
lean_inc_ref(v_a_1334_);
v___x_1500_ = lean_apply_16(v___y_1496_, v___x_1499_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_, lean_box(0));
v___y_1490_ = v___y_1497_;
v___y_1491_ = v___y_1498_;
v___y_1492_ = v___x_1500_;
goto v___jp_1489_;
}
v___jp_1501_:
{
lean_object* v___y_1502_; uint8_t v___y_1503_; lean_object* v___x_1504_; uint8_t v___x_1505_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__2___redArg(v_a_1347_);
v___y_1502_ = _res.v0;
v___y_1503_ = _res.v1;
}
v___x_1504_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1505_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel_spec__3(v_options_1417_, v___x_1504_);
if (v___x_1505_ == 0)
{
lean_object* v___x_1506_; lean_object* v___y_1507_; uint8_t v___y_1508_; 
v___x_1506_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination(v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_);
v___y_1507_ = _res.v0;
v___y_1508_ = _res.v1;
}
if (v___y_1508_ == 0)
{
lean_object* v___y_1509_; uint8_t v___y_1510_; 
lean_dec(v___y_1507_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_checkBitVec(v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_);
v___y_1509_ = _res.v0;
v___y_1510_ = _res.v1;
}
if (v___y_1510_ == 0)
{
if (lean_obj_tag(v___y_1509_) == 0)
{
lean_object* v_a_1511_; lean_object* v___f_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; uint8_t v___x_1515_; 
v_a_1511_ = lean_ctor_get(v___y_1509_, 0);
lean_inc_n(v_a_1511_, 2);
lean_dec_ref_known(v___y_1509_, 1);
v___f_1512_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__1___boxed), 17, 1);
lean_closure_set(v___f_1512_, 0, v_a_1511_);
v___x_1513_ = lean_array_get_size(v_lastCex_1333_);
v___x_1514_ = lean_array_get_size(v_a_1511_);
v___x_1515_ = lean_nat_dec_eq(v___x_1513_, v___x_1514_);
if (v___x_1515_ == 0)
{
lean_dec(v_a_1511_);
v___y_1496_ = v___f_1512_;
v___y_1497_ = v___x_1506_;
v___y_1498_ = v___y_1502_;
goto v___jp_1495_;
}
else
{
uint8_t v___x_1516_; 
v___x_1516_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__0___redArg(v_lastCex_1333_, v_a_1511_, v___x_1513_);
lean_dec(v_a_1511_);
if (v___x_1516_ == 0)
{
v___y_1496_ = v___f_1512_;
v___y_1497_ = v___x_1506_;
v___y_1498_ = v___y_1502_;
goto v___jp_1495_;
}
else
{
lean_object* v___x_1517_; lean_object* v___y_1518_; uint8_t v___y_1519_; 
lean_dec_ref(v___f_1512_);
v___x_1517_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0___redArg(v___x_1517_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_);
v___y_1518_ = _res.v0;
v___y_1519_ = _res.v1;
}
v___y_1485_ = v___x_1506_;
v___y_1486_ = v___y_1502_;
v_a_1487_ = v___y_1518_;
goto v___jp_1484_;
}
}
}
else
{
lean_object* v_a_1520_; lean_object* v___x_1522_; uint8_t v_isShared_1523_; uint8_t v_isSharedCheck_1530_; 
v_a_1520_ = lean_ctor_get(v___y_1509_, 0);
v_isSharedCheck_1530_ = !lean_is_exclusive(v___y_1509_);
if (v_isSharedCheck_1530_ == 0)
{
v___x_1522_ = v___y_1509_;
v_isShared_1523_ = v_isSharedCheck_1530_;
goto v_resetjp_1521_;
}
else
{
lean_inc(v_a_1520_);
lean_dec(v___y_1509_);
v___x_1522_ = lean_box(0);
v_isShared_1523_ = v_isSharedCheck_1530_;
goto v_resetjp_1521_;
}
v_resetjp_1521_:
{
lean_object* v___x_1524_; lean_object* v___y_1525_; uint8_t v___y_1526_; 
v___x_1524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1524_, 0, v_a_1520_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___redArg(v___x_1524_, v_a_1335_);
v___y_1525_ = _res.v0;
v___y_1526_ = _res.v1;
}
if (v___y_1526_ == 0)
{
lean_object* v___x_1528_; 
if (v_isShared_1523_ == 0)
{
lean_ctor_set(v___x_1522_, 0, v___y_1525_);
v___x_1528_ = v___x_1522_;
goto v_reusejp_1527_;
}
else
{
lean_object* v_reuseFailAlloc_1529_; 
v_reuseFailAlloc_1529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1529_, 0, v___y_1525_);
v___x_1528_ = v_reuseFailAlloc_1529_;
goto v_reusejp_1527_;
}
v_reusejp_1527_:
{
v___y_1480_ = v___x_1506_;
v___y_1481_ = v___y_1502_;
v_a_1482_ = v___x_1528_;
goto v___jp_1479_;
}
}
else
{
lean_del_object(v___x_1522_);
v___y_1485_ = v___x_1506_;
v___y_1486_ = v___y_1502_;
v_a_1487_ = v___y_1525_;
goto v___jp_1484_;
}
}
}
}
else
{
v___y_1485_ = v___x_1506_;
v___y_1486_ = v___y_1502_;
v_a_1487_ = v___y_1509_;
goto v___jp_1484_;
}
}
else
{
v___y_1485_ = v___x_1506_;
v___y_1486_ = v___y_1502_;
v_a_1487_ = v___y_1507_;
goto v___jp_1484_;
}
}
else
{
lean_object* v___x_1531_; lean_object* v___y_1532_; uint8_t v___y_1533_; 
v___x_1531_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination(v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_);
v___y_1532_ = _res.v0;
v___y_1533_ = _res.v1;
}
if (v___y_1533_ == 0)
{
lean_object* v___y_1534_; uint8_t v___y_1535_; 
lean_dec(v___y_1532_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_checkBitVec(v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_);
v___y_1534_ = _res.v0;
v___y_1535_ = _res.v1;
}
if (v___y_1535_ == 0)
{
if (lean_obj_tag(v___y_1534_) == 0)
{
lean_object* v_a_1536_; lean_object* v___f_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; uint8_t v___x_1540_; 
v_a_1536_ = lean_ctor_get(v___y_1534_, 0);
lean_inc_n(v_a_1536_, 2);
lean_dec_ref_known(v___y_1534_, 1);
v___f_1537_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___lam__1___boxed), 17, 1);
lean_closure_set(v___f_1537_, 0, v_a_1536_);
v___x_1538_ = lean_array_get_size(v_lastCex_1333_);
v___x_1539_ = lean_array_get_size(v_a_1536_);
v___x_1540_ = lean_nat_dec_eq(v___x_1538_, v___x_1539_);
if (v___x_1540_ == 0)
{
lean_dec(v_a_1536_);
v___y_1458_ = v___x_1531_;
v___y_1459_ = v___y_1502_;
v___y_1460_ = v___f_1537_;
goto v___jp_1457_;
}
else
{
uint8_t v___x_1541_; 
v___x_1541_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__0___redArg(v_lastCex_1333_, v_a_1536_, v___x_1538_);
lean_dec(v_a_1536_);
if (v___x_1541_ == 0)
{
v___y_1458_ = v___x_1531_;
v___y_1459_ = v___y_1502_;
v___y_1460_ = v___f_1537_;
goto v___jp_1457_;
}
else
{
lean_object* v___x_1542_; lean_object* v___y_1543_; uint8_t v___y_1544_; 
lean_dec_ref(v___f_1537_);
v___x_1542_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0___redArg(v___x_1542_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_);
v___y_1543_ = _res.v0;
v___y_1544_ = _res.v1;
}
v___y_1442_ = v___x_1531_;
v___y_1443_ = v___y_1502_;
v_a_1444_ = v___y_1543_;
goto v___jp_1441_;
}
}
}
else
{
lean_object* v_a_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1555_; 
v_a_1545_ = lean_ctor_get(v___y_1534_, 0);
v_isSharedCheck_1555_ = !lean_is_exclusive(v___y_1534_);
if (v_isSharedCheck_1555_ == 0)
{
v___x_1547_ = v___y_1534_;
v_isShared_1548_ = v_isSharedCheck_1555_;
goto v_resetjp_1546_;
}
else
{
lean_inc(v_a_1545_);
lean_dec(v___y_1534_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1555_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
lean_object* v___x_1549_; lean_object* v___y_1550_; uint8_t v___y_1551_; 
v___x_1549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1549_, 0, v_a_1545_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___redArg(v___x_1549_, v_a_1335_);
v___y_1550_ = _res.v0;
v___y_1551_ = _res.v1;
}
if (v___y_1551_ == 0)
{
lean_object* v___x_1553_; 
if (v_isShared_1548_ == 0)
{
lean_ctor_set(v___x_1547_, 0, v___y_1550_);
v___x_1553_ = v___x_1547_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1554_; 
v_reuseFailAlloc_1554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1554_, 0, v___y_1550_);
v___x_1553_ = v_reuseFailAlloc_1554_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
v___y_1447_ = v___x_1531_;
v___y_1448_ = v___y_1502_;
v_a_1449_ = v___x_1553_;
goto v___jp_1446_;
}
}
else
{
lean_del_object(v___x_1547_);
v___y_1442_ = v___x_1531_;
v___y_1443_ = v___y_1502_;
v_a_1444_ = v___y_1550_;
goto v___jp_1441_;
}
}
}
}
else
{
v___y_1442_ = v___x_1531_;
v___y_1443_ = v___y_1502_;
v_a_1444_ = v___y_1534_;
goto v___jp_1441_;
}
}
else
{
v___y_1442_ = v___x_1531_;
v___y_1443_ = v___y_1502_;
v_a_1444_ = v___y_1532_;
goto v___jp_1441_;
}
}
}
}
v___jp_1349_:
{
lean_object* v___y_1365_; uint8_t v___y_1366_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_traceModel(v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_);
v___y_1365_ = _res.v0;
v___y_1366_ = _res.v1;
}
if (v___y_1366_ == 0)
{
lean_object* v___y_1367_; uint8_t v___y_1368_; 
lean_dec(v___y_1365_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_CounterExample_ofArray(v___y_1350_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_);
v___y_1367_ = _res.v0;
v___y_1368_ = _res.v1;
}
if (v___y_1368_ == 0)
{
lean_object* v___y_1369_; uint8_t v___y_1370_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTheories(v___y_1367_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_);
v___y_1369_ = _res.v0;
v___y_1370_ = _res.v1;
}
if (v___y_1370_ == 0)
{
lean_object* v___x_1371_; uint8_t v_tag_1372_; 
lean_dec(v___y_1369_);
v___x_1371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1371_, 0, v___y_1350_);
v_tag_1372_ = 0;
struct lean_results_1 _res = {v___x_1371_, v_tag_1372_};
return _res;
}
else
{
uint8_t v_tag_1373_; 
lean_dec_ref(v___y_1350_);
v_tag_1373_ = 1;
struct lean_results_1 _res = {v___y_1369_, v_tag_1373_};
return _res;
}
}
else
{
uint8_t v_tag_1374_; 
lean_dec_ref(v___y_1350_);
v_tag_1374_ = 1;
struct lean_results_1 _res = {v___y_1367_, v_tag_1374_};
return _res;
}
}
else
{
uint8_t v_tag_1375_; 
lean_dec_ref(v___y_1350_);
v_tag_1375_ = 1;
struct lean_results_1 _res = {v___y_1365_, v_tag_1375_};
return _res;
}
}
v___jp_1376_:
{
lean_object* v___y_1391_; uint8_t v___y_1392_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_checkBitVec(v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_);
v___y_1391_ = _res.v0;
v___y_1392_ = _res.v1;
}
if (v___y_1392_ == 0)
{
if (lean_obj_tag(v___y_1391_) == 0)
{
lean_object* v_a_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; uint8_t v___x_1396_; 
v_a_1393_ = lean_ctor_get(v___y_1391_, 0);
lean_inc(v_a_1393_);
lean_dec_ref_known(v___y_1391_, 1);
v___x_1394_ = lean_array_get_size(v_lastCex_1333_);
v___x_1395_ = lean_array_get_size(v_a_1393_);
v___x_1396_ = lean_nat_dec_eq(v___x_1394_, v___x_1395_);
if (v___x_1396_ == 0)
{
v___y_1350_ = v_a_1393_;
v___y_1351_ = v___y_1377_;
v___y_1352_ = v___y_1378_;
v___y_1353_ = v___y_1379_;
v___y_1354_ = v___y_1380_;
v___y_1355_ = v___y_1381_;
v___y_1356_ = v___y_1382_;
v___y_1357_ = v___y_1383_;
v___y_1358_ = v___y_1384_;
v___y_1359_ = v___y_1385_;
v___y_1360_ = v___y_1386_;
v___y_1361_ = v___y_1387_;
v___y_1362_ = v___y_1388_;
v___y_1363_ = v___y_1389_;
v___y_1364_ = v___y_1390_;
goto v___jp_1349_;
}
else
{
uint8_t v___x_1397_; 
v___x_1397_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__0___redArg(v_lastCex_1333_, v_a_1393_, v___x_1394_);
if (v___x_1397_ == 0)
{
v___y_1350_ = v_a_1393_;
v___y_1351_ = v___y_1377_;
v___y_1352_ = v___y_1378_;
v___y_1353_ = v___y_1379_;
v___y_1354_ = v___y_1380_;
v___y_1355_ = v___y_1381_;
v___y_1356_ = v___y_1382_;
v___y_1357_ = v___y_1383_;
v___y_1358_ = v___y_1384_;
v___y_1359_ = v___y_1385_;
v___y_1360_ = v___y_1386_;
v___y_1361_ = v___y_1387_;
v___y_1362_ = v___y_1388_;
v___y_1363_ = v___y_1389_;
v___y_1364_ = v___y_1390_;
goto v___jp_1349_;
}
else
{
lean_object* v___x_1398_; lean_object* v___y_1399_; uint8_t v___y_1400_; uint8_t v_tag_1401_; 
lean_dec(v_a_1393_);
v___x_1398_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_checkTermination_spec__0___redArg(v___x_1398_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_);
v___y_1399_ = _res.v0;
v___y_1400_ = _res.v1;
}
v_tag_1401_ = 1;
struct lean_results_1 _res = {v___y_1399_, v_tag_1401_};
return _res;
}
}
}
else
{
lean_object* v_a_1402_; lean_object* v___x_1404_; uint8_t v_isShared_1405_; uint8_t v_isSharedCheck_1414_; 
v_a_1402_ = lean_ctor_get(v___y_1391_, 0);
v_isSharedCheck_1414_ = !lean_is_exclusive(v___y_1391_);
if (v_isSharedCheck_1414_ == 0)
{
v___x_1404_ = v___y_1391_;
v_isShared_1405_ = v_isSharedCheck_1414_;
goto v_resetjp_1403_;
}
else
{
lean_inc(v_a_1402_);
lean_dec(v___y_1391_);
v___x_1404_ = lean_box(0);
v_isShared_1405_ = v_isSharedCheck_1414_;
goto v_resetjp_1403_;
}
v_resetjp_1403_:
{
lean_object* v___x_1406_; lean_object* v___y_1407_; uint8_t v___y_1408_; 
v___x_1406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1406_, 0, v_a_1402_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___redArg(v___x_1406_, v___y_1378_);
v___y_1407_ = _res.v0;
v___y_1408_ = _res.v1;
}
if (v___y_1408_ == 0)
{
lean_object* v___x_1410_; 
if (v_isShared_1405_ == 0)
{
lean_ctor_set(v___x_1404_, 0, v___y_1407_);
v___x_1410_ = v___x_1404_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v___y_1407_);
v___x_1410_ = v_reuseFailAlloc_1412_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
uint8_t v_tag_1411_; 
v_tag_1411_ = 0;
struct lean_results_1 _res = {v___x_1410_, v_tag_1411_};
return _res;
}
}
else
{
uint8_t v_tag_1413_; 
lean_del_object(v___x_1404_);
v_tag_1413_ = 1;
struct lean_results_1 _res = {v___y_1407_, v_tag_1413_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1415_; 
v_tag_1415_ = 1;
struct lean_results_1 _res = {v___y_1391_, v_tag_1415_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep___boxed(lean_object* v_lastCex_1561_, lean_object* v_a_1562_, lean_object* v_a_1563_, lean_object* v_a_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_, lean_object* v_a_1570_, lean_object* v_a_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_, lean_object* v_a_1574_, lean_object* v_a_1575_, lean_object* v_a_1576_){
_start:
{
lean_object* v_res_1577_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep(v_lastCex_1561_, v_a_1562_, v_a_1563_, v_a_1564_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_, v_a_1569_, v_a_1570_, v_a_1571_, v_a_1572_, v_a_1573_, v_a_1574_, v_a_1575_);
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
lean_dec(v_a_1567_);
lean_dec(v_a_1566_);
lean_dec_ref(v_a_1565_);
lean_dec(v_a_1564_);
lean_dec(v_a_1563_);
lean_dec_ref(v_a_1562_);
lean_dec_ref(v_lastCex_1561_);
return v_res_1577_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__0(lean_object* v_xs_1578_, lean_object* v_ys_1579_, lean_object* v_hsz_1580_, lean_object* v_x_1581_, lean_object* v_x_1582_){
_start:
{
uint8_t v___x_1583_; 
v___x_1583_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__0___redArg(v_xs_1578_, v_ys_1579_, v_x_1581_);
return v___x_1583_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__0___boxed(lean_object* v_xs_1584_, lean_object* v_ys_1585_, lean_object* v_hsz_1586_, lean_object* v_x_1587_, lean_object* v_x_1588_){
_start:
{
uint8_t v_res_1589_; lean_object* v_r_1590_; 
v_res_1589_ = l_Array_isEqvAux___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep_spec__0(v_xs_1584_, v_ys_1585_, v_hsz_1586_, v_x_1587_, v_x_1588_);
lean_dec_ref(v_ys_1585_);
lean_dec_ref(v_xs_1584_);
v_r_1590_ = lean_box(v_res_1589_);
return v_r_1590_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_configureSolver___redArg(lean_object* v_a_1591_, lean_object* v_a_1592_){
_start:
{
lean_object* v___y_1594_; uint8_t v___y_1595_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_getSatSolver___redArg(v_a_1592_);
v___y_1594_ = _res.v0;
v___y_1595_ = _res.v1;
}
if (v___y_1595_ == 0)
{
lean_object* v_tacticContext_1596_; lean_object* v_config_1597_; uint8_t v_solverMode_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; uint8_t v_tag_1602_; 
v_tacticContext_1596_ = lean_ctor_get(v_a_1591_, 2);
v_config_1597_ = lean_ctor_get(v_tacticContext_1596_, 5);
v_solverMode_1598_ = lean_ctor_get_uint8(v_config_1597_, sizeof(void*)*3 + 10);
v___x_1599_ = l_Lean_Meta_Tactic_BVDecide_External_SatOptions_ofMode(v_solverMode_1598_);
v___x_1600_ = l_Lean_Meta_Tactic_BVDecide_External_SatOptions_addIncremental(v___x_1599_);
v___x_1601_ = l_Lean_Meta_Tactic_BVDecide_External_SatOptions_configureSolver(v___x_1600_, v___y_1594_);
lean_dec(v___y_1594_);
lean_dec_ref(v___x_1600_);
v_tag_1602_ = 0;
struct lean_results_1 _res = {v___x_1601_, v_tag_1602_};
return _res;
}
else
{
uint8_t v_tag_1603_; 
v_tag_1603_ = 1;
struct lean_results_1 _res = {v___y_1594_, v_tag_1603_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_configureSolver___redArg___boxed(lean_object* v_a_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_){
_start:
{
lean_object* v_res_1607_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_configureSolver___redArg(v_a_1604_, v_a_1605_);
v_res_1607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1607_, 0, _res.v0);
}
lean_dec(v_a_1605_);
lean_dec_ref(v_a_1604_);
return v_res_1607_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_configureSolver(lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_){
_start:
{
return l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_configureSolver___redArg(v_a_1608_, v_a_1609_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_configureSolver___boxed(lean_object* v_a_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_, lean_object* v_a_1633_, lean_object* v_a_1634_, lean_object* v_a_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_, lean_object* v_a_1638_, lean_object* v_a_1639_){
_start:
{
lean_object* v_res_1640_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_configureSolver(v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_, v_a_1629_, v_a_1630_, v_a_1631_, v_a_1632_, v_a_1633_, v_a_1634_, v_a_1635_, v_a_1636_, v_a_1637_, v_a_1638_);
v_res_1640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1640_, 0, _res.v0);
}
lean_dec(v_a_1638_);
lean_dec_ref(v_a_1637_);
lean_dec(v_a_1636_);
lean_dec_ref(v_a_1635_);
lean_dec(v_a_1634_);
lean_dec_ref(v_a_1633_);
lean_dec(v_a_1632_);
lean_dec_ref(v_a_1631_);
lean_dec(v_a_1630_);
lean_dec(v_a_1629_);
lean_dec_ref(v_a_1628_);
lean_dec(v_a_1627_);
lean_dec(v_a_1626_);
lean_dec_ref(v_a_1625_);
return v_res_1640_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__1(size_t v_sz_1641_, size_t v_i_1642_, lean_object* v_bs_1643_){
_start:
{
uint8_t v___x_1644_; 
v___x_1644_ = lean_usize_dec_lt(v_i_1642_, v_sz_1641_);
if (v___x_1644_ == 0)
{
return v_bs_1643_;
}
else
{
lean_object* v_v_1645_; lean_object* v_funExpr_1646_; lean_object* v___x_1647_; lean_object* v_bs_x27_1648_; size_t v___x_1649_; size_t v___x_1650_; lean_object* v___x_1651_; 
v_v_1645_ = lean_array_uget_borrowed(v_bs_1643_, v_i_1642_);
v_funExpr_1646_ = lean_ctor_get(v_v_1645_, 0);
lean_inc_ref(v_funExpr_1646_);
v___x_1647_ = lean_unsigned_to_nat(0u);
v_bs_x27_1648_ = lean_array_uset(v_bs_1643_, v_i_1642_, v___x_1647_);
v___x_1649_ = ((size_t)1ULL);
v___x_1650_ = lean_usize_add(v_i_1642_, v___x_1649_);
v___x_1651_ = lean_array_uset(v_bs_x27_1648_, v_i_1642_, v_funExpr_1646_);
v_i_1642_ = v___x_1650_;
v_bs_1643_ = v___x_1651_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__1___boxed(lean_object* v_sz_1653_, lean_object* v_i_1654_, lean_object* v_bs_1655_){
_start:
{
size_t v_sz_boxed_1656_; size_t v_i_boxed_1657_; lean_object* v_res_1658_; 
v_sz_boxed_1656_ = lean_unbox_usize(v_sz_1653_);
lean_dec(v_sz_1653_);
v_i_boxed_1657_ = lean_unbox_usize(v_i_1654_);
lean_dec(v_i_1654_);
v_res_1658_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__1(v_sz_boxed_1656_, v_i_boxed_1657_, v_bs_1655_);
return v_res_1658_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__0___redArg(lean_object* v_a_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_){
_start:
{
lean_object* v_snd_1675_; lean_object* v___x_1677_; uint8_t v_isShared_1678_; uint8_t v_isSharedCheck_1764_; 
v_snd_1675_ = lean_ctor_get(v_a_1659_, 1);
v_isSharedCheck_1764_ = !lean_is_exclusive(v_a_1659_);
if (v_isSharedCheck_1764_ == 0)
{
lean_object* v_unused_1765_; 
v_unused_1765_ = lean_ctor_get(v_a_1659_, 0);
lean_dec(v_unused_1765_);
v___x_1677_ = v_a_1659_;
v_isShared_1678_ = v_isSharedCheck_1764_;
goto v_resetjp_1676_;
}
else
{
lean_inc(v_snd_1675_);
lean_dec(v_a_1659_);
v___x_1677_ = lean_box(0);
v_isShared_1678_ = v_isSharedCheck_1764_;
goto v_resetjp_1676_;
}
v_resetjp_1676_:
{
lean_object* v___x_1679_; uint8_t v___x_1680_; lean_object* v___x_1681_; uint8_t v_didChange_1682_; 
v___x_1679_ = lean_box(0);
v___x_1680_ = 1;
v___x_1681_ = lean_st_ref_get(v___y_1661_);
v_didChange_1682_ = lean_ctor_get_uint8(v___x_1681_, sizeof(void*)*6);
lean_dec(v___x_1681_);
if (v_didChange_1682_ == 0)
{
lean_object* v___x_1684_; 
if (v_isShared_1678_ == 0)
{
lean_ctor_set(v___x_1677_, 0, v___x_1679_);
v___x_1684_ = v___x_1677_;
goto v_reusejp_1683_;
}
else
{
lean_object* v_reuseFailAlloc_1686_; 
v_reuseFailAlloc_1686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1686_, 0, v___x_1679_);
lean_ctor_set(v_reuseFailAlloc_1686_, 1, v_snd_1675_);
v___x_1684_ = v_reuseFailAlloc_1686_;
goto v_reusejp_1683_;
}
v_reusejp_1683_:
{
uint8_t v_tag_1685_; 
v_tag_1685_ = 0;
struct lean_results_1 _res = {v___x_1684_, v_tag_1685_};
return _res;
}
}
else
{
lean_object* v___y_1687_; uint8_t v___y_1688_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarStep(v_snd_1675_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_);
v___y_1687_ = _res.v0;
v___y_1688_ = _res.v1;
}
if (v___y_1688_ == 0)
{
if (lean_obj_tag(v___y_1687_) == 0)
{
lean_object* v_a_1689_; lean_object* v___x_1691_; uint8_t v_isShared_1692_; uint8_t v_isSharedCheck_1749_; 
lean_dec(v_snd_1675_);
v_a_1689_ = lean_ctor_get(v___y_1687_, 0);
v_isSharedCheck_1749_ = !lean_is_exclusive(v___y_1687_);
if (v_isSharedCheck_1749_ == 0)
{
v___x_1691_ = v___y_1687_;
v_isShared_1692_ = v_isSharedCheck_1749_;
goto v_resetjp_1690_;
}
else
{
lean_inc(v_a_1689_);
lean_dec(v___y_1687_);
v___x_1691_ = lean_box(0);
v_isShared_1692_ = v_isSharedCheck_1749_;
goto v_resetjp_1690_;
}
v_resetjp_1690_:
{
lean_object* v___y_1693_; uint8_t v___y_1694_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps(v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_);
v___y_1693_ = _res.v0;
v___y_1694_ = _res.v1;
}
if (v___y_1694_ == 0)
{
uint8_t v___x_1695_; 
v___x_1695_ = lean_unbox(v___y_1693_);
lean_dec(v___y_1693_);
switch(v___x_1695_)
{
case 0:
{
lean_object* v___y_1696_; uint8_t v___y_1697_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_CegarM_createCert___redArg(v___x_1679_, v___y_1661_);
v___y_1696_ = _res.v0;
v___y_1697_ = _res.v1;
}
if (v___y_1697_ == 0)
{
lean_object* v___x_1699_; 
if (v_isShared_1692_ == 0)
{
lean_ctor_set_tag(v___x_1691_, 1);
lean_ctor_set(v___x_1691_, 0, v___y_1696_);
v___x_1699_ = v___x_1691_;
goto v_reusejp_1698_;
}
else
{
lean_object* v_reuseFailAlloc_1705_; 
v_reuseFailAlloc_1705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1705_, 0, v___y_1696_);
v___x_1699_ = v_reuseFailAlloc_1705_;
goto v_reusejp_1698_;
}
v_reusejp_1698_:
{
lean_object* v___x_1700_; lean_object* v___x_1702_; 
v___x_1700_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1700_, 0, v___x_1699_);
if (v_isShared_1678_ == 0)
{
lean_ctor_set(v___x_1677_, 1, v_a_1689_);
lean_ctor_set(v___x_1677_, 0, v___x_1700_);
v___x_1702_ = v___x_1677_;
goto v_reusejp_1701_;
}
else
{
lean_object* v_reuseFailAlloc_1704_; 
v_reuseFailAlloc_1704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1704_, 0, v___x_1700_);
lean_ctor_set(v_reuseFailAlloc_1704_, 1, v_a_1689_);
v___x_1702_ = v_reuseFailAlloc_1704_;
goto v_reusejp_1701_;
}
v_reusejp_1701_:
{
uint8_t v_tag_1703_; 
v_tag_1703_ = 0;
struct lean_results_1 _res = {v___x_1702_, v_tag_1703_};
return _res;
}
}
}
else
{
uint8_t v_tag_1706_; 
lean_del_object(v___x_1691_);
lean_dec(v_a_1689_);
lean_del_object(v___x_1677_);
v_tag_1706_ = 1;
struct lean_results_1 _res = {v___y_1696_, v_tag_1706_};
return _res;
}
}
case 1:
{
lean_object* v___x_1707_; lean_object* v_satExpr_1708_; lean_object* v_hypQueue_1709_; lean_object* v_usedHyps_1710_; lean_object* v_theoryState_1711_; lean_object* v_solverTimeBudgetMs_1712_; lean_object* v_roundBudget_1713_; lean_object* v___x_1715_; uint8_t v_isShared_1716_; uint8_t v_isSharedCheck_1726_; 
lean_del_object(v___x_1691_);
v___x_1707_ = lean_st_ref_take(v___y_1661_);
v_satExpr_1708_ = lean_ctor_get(v___x_1707_, 0);
v_hypQueue_1709_ = lean_ctor_get(v___x_1707_, 1);
v_usedHyps_1710_ = lean_ctor_get(v___x_1707_, 2);
v_theoryState_1711_ = lean_ctor_get(v___x_1707_, 3);
v_solverTimeBudgetMs_1712_ = lean_ctor_get(v___x_1707_, 4);
v_roundBudget_1713_ = lean_ctor_get(v___x_1707_, 5);
v_isSharedCheck_1726_ = !lean_is_exclusive(v___x_1707_);
if (v_isSharedCheck_1726_ == 0)
{
v___x_1715_ = v___x_1707_;
v_isShared_1716_ = v_isSharedCheck_1726_;
goto v_resetjp_1714_;
}
else
{
lean_inc(v_roundBudget_1713_);
lean_inc(v_solverTimeBudgetMs_1712_);
lean_inc(v_theoryState_1711_);
lean_inc(v_usedHyps_1710_);
lean_inc(v_hypQueue_1709_);
lean_inc(v_satExpr_1708_);
lean_dec(v___x_1707_);
v___x_1715_ = lean_box(0);
v_isShared_1716_ = v_isSharedCheck_1726_;
goto v_resetjp_1714_;
}
v_resetjp_1714_:
{
lean_object* v___x_1718_; 
if (v_isShared_1716_ == 0)
{
v___x_1718_ = v___x_1715_;
goto v_reusejp_1717_;
}
else
{
lean_object* v_reuseFailAlloc_1725_; 
v_reuseFailAlloc_1725_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1725_, 0, v_satExpr_1708_);
lean_ctor_set(v_reuseFailAlloc_1725_, 1, v_hypQueue_1709_);
lean_ctor_set(v_reuseFailAlloc_1725_, 2, v_usedHyps_1710_);
lean_ctor_set(v_reuseFailAlloc_1725_, 3, v_theoryState_1711_);
lean_ctor_set(v_reuseFailAlloc_1725_, 4, v_solverTimeBudgetMs_1712_);
lean_ctor_set(v_reuseFailAlloc_1725_, 5, v_roundBudget_1713_);
v___x_1718_ = v_reuseFailAlloc_1725_;
goto v_reusejp_1717_;
}
v_reusejp_1717_:
{
lean_object* v___x_1719_; lean_object* v___x_1721_; 
lean_ctor_set_uint8(v___x_1718_, sizeof(void*)*6, v___x_1680_);
v___x_1719_ = lean_st_ref_put(v___y_1661_, v___x_1718_);
if (v_isShared_1678_ == 0)
{
lean_ctor_set(v___x_1677_, 1, v_a_1689_);
lean_ctor_set(v___x_1677_, 0, v___x_1679_);
v___x_1721_ = v___x_1677_;
goto v_reusejp_1720_;
}
else
{
lean_object* v_reuseFailAlloc_1724_; 
v_reuseFailAlloc_1724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1724_, 0, v___x_1679_);
lean_ctor_set(v_reuseFailAlloc_1724_, 1, v_a_1689_);
v___x_1721_ = v_reuseFailAlloc_1724_;
goto v_reusejp_1720_;
}
v_reusejp_1720_:
{
v_a_1659_ = v___x_1721_;
goto _start;
}
}
}
}
case 2:
{
uint8_t v___x_1727_; lean_object* v___x_1728_; lean_object* v_satExpr_1729_; lean_object* v_hypQueue_1730_; lean_object* v_usedHyps_1731_; lean_object* v_theoryState_1732_; lean_object* v_solverTimeBudgetMs_1733_; lean_object* v_roundBudget_1734_; lean_object* v___x_1736_; uint8_t v_isShared_1737_; uint8_t v_isSharedCheck_1747_; 
lean_del_object(v___x_1691_);
v___x_1727_ = 0;
v___x_1728_ = lean_st_ref_take(v___y_1661_);
v_satExpr_1729_ = lean_ctor_get(v___x_1728_, 0);
v_hypQueue_1730_ = lean_ctor_get(v___x_1728_, 1);
v_usedHyps_1731_ = lean_ctor_get(v___x_1728_, 2);
v_theoryState_1732_ = lean_ctor_get(v___x_1728_, 3);
v_solverTimeBudgetMs_1733_ = lean_ctor_get(v___x_1728_, 4);
v_roundBudget_1734_ = lean_ctor_get(v___x_1728_, 5);
v_isSharedCheck_1747_ = !lean_is_exclusive(v___x_1728_);
if (v_isSharedCheck_1747_ == 0)
{
v___x_1736_ = v___x_1728_;
v_isShared_1737_ = v_isSharedCheck_1747_;
goto v_resetjp_1735_;
}
else
{
lean_inc(v_roundBudget_1734_);
lean_inc(v_solverTimeBudgetMs_1733_);
lean_inc(v_theoryState_1732_);
lean_inc(v_usedHyps_1731_);
lean_inc(v_hypQueue_1730_);
lean_inc(v_satExpr_1729_);
lean_dec(v___x_1728_);
v___x_1736_ = lean_box(0);
v_isShared_1737_ = v_isSharedCheck_1747_;
goto v_resetjp_1735_;
}
v_resetjp_1735_:
{
lean_object* v___x_1739_; 
if (v_isShared_1737_ == 0)
{
v___x_1739_ = v___x_1736_;
goto v_reusejp_1738_;
}
else
{
lean_object* v_reuseFailAlloc_1746_; 
v_reuseFailAlloc_1746_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1746_, 0, v_satExpr_1729_);
lean_ctor_set(v_reuseFailAlloc_1746_, 1, v_hypQueue_1730_);
lean_ctor_set(v_reuseFailAlloc_1746_, 2, v_usedHyps_1731_);
lean_ctor_set(v_reuseFailAlloc_1746_, 3, v_theoryState_1732_);
lean_ctor_set(v_reuseFailAlloc_1746_, 4, v_solverTimeBudgetMs_1733_);
lean_ctor_set(v_reuseFailAlloc_1746_, 5, v_roundBudget_1734_);
v___x_1739_ = v_reuseFailAlloc_1746_;
goto v_reusejp_1738_;
}
v_reusejp_1738_:
{
lean_object* v___x_1740_; lean_object* v___x_1742_; 
lean_ctor_set_uint8(v___x_1739_, sizeof(void*)*6, v___x_1727_);
v___x_1740_ = lean_st_ref_put(v___y_1661_, v___x_1739_);
if (v_isShared_1678_ == 0)
{
lean_ctor_set(v___x_1677_, 1, v_a_1689_);
lean_ctor_set(v___x_1677_, 0, v___x_1679_);
v___x_1742_ = v___x_1677_;
goto v_reusejp_1741_;
}
else
{
lean_object* v_reuseFailAlloc_1745_; 
v_reuseFailAlloc_1745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1745_, 0, v___x_1679_);
lean_ctor_set(v_reuseFailAlloc_1745_, 1, v_a_1689_);
v___x_1742_ = v_reuseFailAlloc_1745_;
goto v_reusejp_1741_;
}
v_reusejp_1741_:
{
v_a_1659_ = v___x_1742_;
goto _start;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_1748_; 
lean_del_object(v___x_1691_);
lean_dec(v_a_1689_);
lean_del_object(v___x_1677_);
v_tag_1748_ = 1;
struct lean_results_1 _res = {v___y_1693_, v_tag_1748_};
return _res;
}
}
}
else
{
lean_object* v_a_1750_; lean_object* v___x_1752_; uint8_t v_isShared_1753_; uint8_t v_isSharedCheck_1762_; 
v_a_1750_ = lean_ctor_get(v___y_1687_, 0);
v_isSharedCheck_1762_ = !lean_is_exclusive(v___y_1687_);
if (v_isSharedCheck_1762_ == 0)
{
v___x_1752_ = v___y_1687_;
v_isShared_1753_ = v_isSharedCheck_1762_;
goto v_resetjp_1751_;
}
else
{
lean_inc(v_a_1750_);
lean_dec(v___y_1687_);
v___x_1752_ = lean_box(0);
v_isShared_1753_ = v_isSharedCheck_1762_;
goto v_resetjp_1751_;
}
v_resetjp_1751_:
{
lean_object* v___x_1755_; 
if (v_isShared_1753_ == 0)
{
v___x_1755_ = v___x_1752_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1761_; 
v_reuseFailAlloc_1761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1761_, 0, v_a_1750_);
v___x_1755_ = v_reuseFailAlloc_1761_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
lean_object* v___x_1756_; lean_object* v___x_1758_; 
v___x_1756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1756_, 0, v___x_1755_);
if (v_isShared_1678_ == 0)
{
lean_ctor_set(v___x_1677_, 0, v___x_1756_);
v___x_1758_ = v___x_1677_;
goto v_reusejp_1757_;
}
else
{
lean_object* v_reuseFailAlloc_1760_; 
v_reuseFailAlloc_1760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1760_, 0, v___x_1756_);
lean_ctor_set(v_reuseFailAlloc_1760_, 1, v_snd_1675_);
v___x_1758_ = v_reuseFailAlloc_1760_;
goto v_reusejp_1757_;
}
v_reusejp_1757_:
{
uint8_t v_tag_1759_; 
v_tag_1759_ = 0;
struct lean_results_1 _res = {v___x_1758_, v_tag_1759_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1763_; 
lean_del_object(v___x_1677_);
lean_dec(v_snd_1675_);
v_tag_1763_ = 1;
struct lean_results_1 _res = {v___y_1687_, v_tag_1763_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__0___redArg___boxed(lean_object* v_a_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_){
_start:
{
lean_object* v_res_1782_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__0___redArg(v_a_1766_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_, v___y_1772_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_);
v_res_1782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1782_, 0, _res.v0);
}
lean_dec(v___y_1780_);
lean_dec_ref(v___y_1779_);
lean_dec(v___y_1778_);
lean_dec_ref(v___y_1777_);
lean_dec(v___y_1776_);
lean_dec_ref(v___y_1775_);
lean_dec(v___y_1774_);
lean_dec_ref(v___y_1773_);
lean_dec(v___y_1772_);
lean_dec(v___y_1771_);
lean_dec_ref(v___y_1770_);
lean_dec(v___y_1769_);
lean_dec(v___y_1768_);
lean_dec_ref(v___y_1767_);
return v_res_1782_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop(lean_object* v_ctx_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_, lean_object* v_a_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_, lean_object* v_a_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_){
_start:
{
lean_object* v_lastCex_1804_; uint8_t v___x_1805_; lean_object* v___x_1806_; lean_object* v_theoryState_1807_; lean_object* v_eprState_1808_; lean_object* v___x_1809_; lean_object* v_config_1810_; lean_object* v_satExpr_1811_; lean_object* v_unusedHypotheses_1812_; lean_object* v_timeout_1813_; lean_object* v_cegarRounds_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v_a_1821_; lean_object* v___x_1824_; lean_object* v_satExpr_1825_; lean_object* v_hypQueue_1826_; lean_object* v_usedHyps_1827_; lean_object* v_theoryState_1828_; lean_object* v_solverTimeBudgetMs_1829_; lean_object* v_roundBudget_1830_; lean_object* v___x_1832_; uint8_t v_isShared_1833_; uint8_t v_isSharedCheck_1859_; 
v_lastCex_1804_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop___closed__0));
v___x_1805_ = 1;
v___x_1806_ = lean_st_ref_get(v_a_1793_);
v_theoryState_1807_ = lean_ctor_get(v___x_1806_, 4);
lean_inc_ref(v_theoryState_1807_);
lean_dec(v___x_1806_);
v_eprState_1808_ = lean_ctor_get(v_theoryState_1807_, 1);
lean_inc_ref(v_eprState_1808_);
lean_dec_ref(v_theoryState_1807_);
v___x_1809_ = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic_0__Lean_Meta_Tactic_BVDecide_CegarM_TheoryState_new(v_eprState_1808_);
lean_dec_ref(v_eprState_1808_);
v_config_1810_ = lean_ctor_get(v_ctx_1788_, 5);
v_satExpr_1811_ = lean_ctor_get(v_a_1790_, 0);
v_unusedHypotheses_1812_ = lean_ctor_get(v_a_1790_, 1);
v_timeout_1813_ = lean_ctor_get(v_config_1810_, 0);
v_cegarRounds_1814_ = lean_ctor_get(v_config_1810_, 2);
v___x_1815_ = lean_unsigned_to_nat(1000u);
v___x_1816_ = lean_nat_mul(v_timeout_1813_, v___x_1815_);
lean_inc(v_cegarRounds_1814_);
lean_inc_ref(v_satExpr_1811_);
v___x_1817_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v___x_1817_, 0, v_satExpr_1811_);
lean_ctor_set(v___x_1817_, 1, v_lastCex_1804_);
lean_ctor_set(v___x_1817_, 2, v_lastCex_1804_);
lean_ctor_set(v___x_1817_, 3, v___x_1809_);
lean_ctor_set(v___x_1817_, 4, v___x_1816_);
lean_ctor_set(v___x_1817_, 5, v_cegarRounds_1814_);
lean_ctor_set_uint8(v___x_1817_, sizeof(void*)*6, v___x_1805_);
lean_inc_ref(v_unusedHypotheses_1812_);
lean_inc(v_a_1789_);
v___x_1818_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1818_, 0, v_a_1789_);
lean_ctor_set(v___x_1818_, 1, v_unusedHypotheses_1812_);
lean_ctor_set(v___x_1818_, 2, v_ctx_1788_);
v___x_1819_ = lean_st_mk_ref(v___x_1817_);
v___x_1824_ = lean_st_ref_take(v___x_1819_);
v_satExpr_1825_ = lean_ctor_get(v___x_1824_, 0);
v_hypQueue_1826_ = lean_ctor_get(v___x_1824_, 1);
v_usedHyps_1827_ = lean_ctor_get(v___x_1824_, 2);
v_theoryState_1828_ = lean_ctor_get(v___x_1824_, 3);
v_solverTimeBudgetMs_1829_ = lean_ctor_get(v___x_1824_, 4);
v_roundBudget_1830_ = lean_ctor_get(v___x_1824_, 5);
v_isSharedCheck_1859_ = !lean_is_exclusive(v___x_1824_);
if (v_isSharedCheck_1859_ == 0)
{
v___x_1832_ = v___x_1824_;
v_isShared_1833_ = v_isSharedCheck_1859_;
goto v_resetjp_1831_;
}
else
{
lean_inc(v_roundBudget_1830_);
lean_inc(v_solverTimeBudgetMs_1829_);
lean_inc(v_theoryState_1828_);
lean_inc(v_usedHyps_1827_);
lean_inc(v_hypQueue_1826_);
lean_inc(v_satExpr_1825_);
lean_dec(v___x_1824_);
v___x_1832_ = lean_box(0);
v_isShared_1833_ = v_isSharedCheck_1859_;
goto v_resetjp_1831_;
}
v___jp_1820_:
{
lean_object* v___x_1822_; uint8_t v_tag_1823_; 
v___x_1822_ = lean_st_ref_get(v___x_1819_);
lean_dec(v___x_1819_);
lean_dec(v___x_1822_);
v_tag_1823_ = 0;
struct lean_results_1 _res = {v_a_1821_, v_tag_1823_};
return _res;
}
v_resetjp_1831_:
{
lean_object* v___x_1835_; 
if (v_isShared_1833_ == 0)
{
v___x_1835_ = v___x_1832_;
goto v_reusejp_1834_;
}
else
{
lean_object* v_reuseFailAlloc_1858_; 
v_reuseFailAlloc_1858_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1858_, 0, v_satExpr_1825_);
lean_ctor_set(v_reuseFailAlloc_1858_, 1, v_hypQueue_1826_);
lean_ctor_set(v_reuseFailAlloc_1858_, 2, v_usedHyps_1827_);
lean_ctor_set(v_reuseFailAlloc_1858_, 3, v_theoryState_1828_);
lean_ctor_set(v_reuseFailAlloc_1858_, 4, v_solverTimeBudgetMs_1829_);
lean_ctor_set(v_reuseFailAlloc_1858_, 5, v_roundBudget_1830_);
v___x_1835_ = v_reuseFailAlloc_1858_;
goto v_reusejp_1834_;
}
v_reusejp_1834_:
{
lean_object* v___x_1836_; lean_object* v___y_1837_; uint8_t v___y_1838_; 
lean_ctor_set_uint8(v___x_1835_, sizeof(void*)*6, v___x_1805_);
v___x_1836_ = lean_st_ref_put(v___x_1819_, v___x_1835_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_configureSolver___redArg(v___x_1818_, v___x_1819_);
v___y_1837_ = _res.v0;
v___y_1838_ = _res.v1;
}
if (v___y_1838_ == 0)
{
lean_object* v___x_1839_; lean_object* v___y_1840_; uint8_t v___y_1841_; 
lean_dec(v___y_1837_);
v___x_1839_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop___closed__1));
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__0___redArg(v___x_1839_, v___x_1818_, v___x_1819_, v_a_1791_, v_a_1792_, v_a_1793_, v_a_1794_, v_a_1795_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_, v_a_1802_);
v___y_1840_ = _res.v0;
v___y_1841_ = _res.v1;
}
lean_dec_ref_known(v___x_1818_, 3);
if (v___y_1841_ == 0)
{
lean_object* v_fst_1842_; 
v_fst_1842_ = lean_ctor_get(v___y_1840_, 0);
if (!lean_is_scalar(v_fst_1842_))
{
lean_object* v_val_1855_; 
lean_inc_ref(v_fst_1842_);
lean_dec(v___y_1840_);
lean_dec(v_a_1789_);
v_val_1855_ = lean_ctor_get(v_fst_1842_, 0);
lean_inc(v_val_1855_);
lean_dec_ref_known(v_fst_1842_, 1);
v_a_1821_ = v_val_1855_;
goto v___jp_1820_;
}
else
{
lean_object* v_snd_1843_; lean_object* v___y_1844_; uint8_t v___y_1845_; lean_object* v___x_1846_; lean_object* v_theoryState_1847_; lean_object* v_funState_1848_; lean_object* v_atoms_1849_; size_t v_sz_1850_; size_t v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; 
v_snd_1843_ = lean_ctor_get(v___y_1840_, 1);
lean_inc(v_snd_1843_);
lean_dec(v___y_1840_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_mkEquations___redArg(v_snd_1843_);
v___y_1844_ = _res.v0;
v___y_1845_ = _res.v1;
}
lean_dec(v_snd_1843_);
v___x_1846_ = lean_st_ref_get(v_a_1793_);
v_theoryState_1847_ = lean_ctor_get(v___x_1846_, 4);
lean_inc_ref(v_theoryState_1847_);
lean_dec(v___x_1846_);
v_funState_1848_ = lean_ctor_get(v_theoryState_1847_, 0);
lean_inc_ref(v_funState_1848_);
lean_dec_ref(v_theoryState_1847_);
v_atoms_1849_ = lean_ctor_get(v_funState_1848_, 0);
lean_inc_ref(v_atoms_1849_);
lean_dec_ref(v_funState_1848_);
v_sz_1850_ = lean_array_size(v_atoms_1849_);
v___x_1851_ = ((size_t)0ULL);
v___x_1852_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__1(v_sz_1850_, v___x_1851_, v_atoms_1849_);
lean_inc_ref(v_unusedHypotheses_1812_);
v___x_1853_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1853_, 0, v_a_1789_);
lean_ctor_set(v___x_1853_, 1, v_unusedHypotheses_1812_);
lean_ctor_set(v___x_1853_, 2, v___y_1844_);
lean_ctor_set(v___x_1853_, 3, v___x_1852_);
v___x_1854_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1854_, 0, v___x_1853_);
v_a_1821_ = v___x_1854_;
goto v___jp_1820_;
}
}
else
{
uint8_t v_tag_1856_; 
lean_dec(v___x_1819_);
lean_dec(v_a_1789_);
v_tag_1856_ = 1;
struct lean_results_1 _res = {v___y_1840_, v_tag_1856_};
return _res;
}
}
else
{
uint8_t v_tag_1857_; 
lean_dec(v___x_1819_);
lean_dec_ref_known(v___x_1818_, 3);
lean_dec(v_a_1789_);
v_tag_1857_ = 1;
struct lean_results_1 _res = {v___y_1837_, v_tag_1857_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop___boxed(lean_object* v_ctx_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_, lean_object* v_a_1863_, lean_object* v_a_1864_, lean_object* v_a_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_){
_start:
{
lean_object* v_res_1876_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop(v_ctx_1860_, v_a_1861_, v_a_1862_, v_a_1863_, v_a_1864_, v_a_1865_, v_a_1866_, v_a_1867_, v_a_1868_, v_a_1869_, v_a_1870_, v_a_1871_, v_a_1872_, v_a_1873_, v_a_1874_);
v_res_1876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1876_, 0, _res.v0);
}
lean_dec(v_a_1874_);
lean_dec_ref(v_a_1873_);
lean_dec(v_a_1872_);
lean_dec_ref(v_a_1871_);
lean_dec(v_a_1870_);
lean_dec_ref(v_a_1869_);
lean_dec(v_a_1868_);
lean_dec_ref(v_a_1867_);
lean_dec(v_a_1866_);
lean_dec(v_a_1865_);
lean_dec_ref(v_a_1864_);
lean_dec(v_a_1863_);
lean_dec_ref(v_a_1862_);
return v_res_1876_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__0(lean_object* v_inst_1877_, lean_object* v_a_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__0___redArg(v_a_1878_, v___y_1879_, v___y_1880_, v___y_1881_, v___y_1882_, v___y_1883_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_, v___y_1891_, v___y_1892_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__0___boxed(lean_object** _args){
lean_object* v_inst_1896_ = _args[0];
lean_object* v_a_1897_ = _args[1];
lean_object* v___y_1898_ = _args[2];
lean_object* v___y_1899_ = _args[3];
lean_object* v___y_1900_ = _args[4];
lean_object* v___y_1901_ = _args[5];
lean_object* v___y_1902_ = _args[6];
lean_object* v___y_1903_ = _args[7];
lean_object* v___y_1904_ = _args[8];
lean_object* v___y_1905_ = _args[9];
lean_object* v___y_1906_ = _args[10];
lean_object* v___y_1907_ = _args[11];
lean_object* v___y_1908_ = _args[12];
lean_object* v___y_1909_ = _args[13];
lean_object* v___y_1910_ = _args[14];
lean_object* v___y_1911_ = _args[15];
lean_object* v___y_1912_ = _args[16];
_start:
{
lean_object* v_res_1913_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop_spec__0(v_inst_1896_, v_a_1897_, v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_, v___y_1905_, v___y_1906_, v___y_1907_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_);
v_res_1913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1913_, 0, _res.v0);
}
lean_dec(v___y_1911_);
lean_dec_ref(v___y_1910_);
lean_dec(v___y_1909_);
lean_dec_ref(v___y_1908_);
lean_dec(v___y_1907_);
lean_dec_ref(v___y_1906_);
lean_dec(v___y_1905_);
lean_dec_ref(v___y_1904_);
lean_dec(v___y_1903_);
lean_dec(v___y_1902_);
lean_dec_ref(v___y_1901_);
lean_dec(v___y_1900_);
lean_dec(v___y_1899_);
lean_dec_ref(v___y_1898_);
return v_res_1913_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_cegarBlaster(lean_object* v_ctx_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_, lean_object* v_a_1924_, lean_object* v_a_1925_, lean_object* v_a_1926_, lean_object* v_a_1927_, lean_object* v_a_1928_, lean_object* v_a_1929_){
_start:
{
lean_object* v_config_1931_; uint8_t v___x_1932_; 
v_config_1931_ = lean_ctor_get(v_ctx_1915_, 5);
v___x_1932_ = l_Lean_Elab_Tactic_BVDecide_BVDecideConfig_needsIncremental(v_config_1931_);
if (v___x_1932_ == 0)
{
lean_object* v___x_1933_; lean_object* v___x_1934_; 
v___x_1933_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_cegarBlaster___closed__0));
v___x_1934_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_lratBitblaster___boxed), 16, 1);
lean_closure_set(v___x_1934_, 0, v_ctx_1915_);
return l_Lean_Meta_Tactic_BVDecide_UnsatProver_map___redArg(v___x_1933_, v___x_1934_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_, v_a_1923_, v_a_1924_, v_a_1925_, v_a_1926_, v_a_1927_, v_a_1928_, v_a_1929_);
}
else
{
lean_object* v___y_1937_; uint8_t v___y_1938_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Prover_Cegar_0__Lean_Meta_Tactic_BVDecide_cegarBlaster_cegarLoop(v_ctx_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_, v_a_1923_, v_a_1924_, v_a_1925_, v_a_1926_, v_a_1927_, v_a_1928_, v_a_1929_);
v___y_1937_ = _res.v0;
v___y_1938_ = _res.v1;
}
lean_dec_ref(v_a_1917_);
struct lean_results_1 _res = {v___y_1937_, v___y_1938_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_cegarBlaster___boxed(lean_object* v_ctx_1939_, lean_object* v_a_1940_, lean_object* v_a_1941_, lean_object* v_a_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_){
_start:
{
lean_object* v_res_1955_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_cegarBlaster(v_ctx_1939_, v_a_1940_, v_a_1941_, v_a_1942_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_, v_a_1947_, v_a_1948_, v_a_1949_, v_a_1950_, v_a_1951_, v_a_1952_, v_a_1953_);
v_res_1955_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1955_, 0, _res.v0);
}
lean_dec(v_a_1953_);
lean_dec_ref(v_a_1952_);
lean_dec(v_a_1951_);
lean_dec_ref(v_a_1950_);
lean_dec(v_a_1949_);
lean_dec_ref(v_a_1948_);
lean_dec(v_a_1947_);
lean_dec_ref(v_a_1946_);
lean_dec(v_a_1945_);
lean_dec(v_a_1944_);
lean_dec_ref(v_a_1943_);
lean_dec(v_a_1942_);
return v_res_1955_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_BitVec(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Function(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Epr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Bitblast(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_External(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_BitVec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Function(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Epr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Bitblast(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_External(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_BitVec(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Function(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Epr(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Lemmas(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Bitblast(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_External(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_BitVec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Function(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Epr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Subsolver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Prover_Bitblast(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_External(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar(builtin);
}
#ifdef __cplusplus
}
#endif
