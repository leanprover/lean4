// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.Normalize.CollectHyps
// Imports: public import Lean.Meta.Tactic.BVDecide.Normalize.Basic import Lean.Elab.Tactic.FalseOrByContra import Lean.Meta.Tactic.Grind.Types import Lean.Meta.Sym.InstantiateMVarsS import Lean.Meta.Sym.InferType import Lean.Meta.Sym.LitValues import Lean.Meta.Sym.Util import Lean.Meta.Sym.Grind import Lean.Meta.Tactic.Grind.Util import Lean.Meta.Sym.Intro import Lean.Meta.Tactic.Grind.Simp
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
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_Goal_getENode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_ENode_isRoot(lean_object*);
lean_object* l_Lean_Meta_Sym_getUInt64Value_x3f___boxed(lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_getEqc(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Meta_Sym_getInt64Value_x3f___boxed(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_inferType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn_x27(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isConstructorApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Meta_Sym_isNatValue(lean_object*);
lean_object* l_Lean_Meta_Sym_getBitVecValue_x3f___boxed(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqBoolTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqBoolFalse___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getBoolFalseExpr___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getBoolTrueExpr___redArg(lean_object*);
lean_object* l_Lean_Meta_Sym_getUInt8Value_x3f___boxed(lean_object*);
lean_object* l_Lean_Meta_Sym_getUInt16Value_x3f___boxed(lean_object*);
lean_object* l_Lean_Meta_Sym_getUInt32Value_x3f___boxed(lean_object*);
lean_object* l_Lean_Meta_Sym_getInt8Value_x3f___boxed(lean_object*);
lean_object* l_Lean_Meta_Sym_getInt16Value_x3f___boxed(lean_object*);
lean_object* l_Lean_Meta_Sym_getInt32Value_x3f___boxed(lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_hasSameType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getUserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_preprocessLight___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getTrueExpr___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEqTrueProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkOfEqTrue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getFalseExpr___redArg(lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEqFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkOfEqFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getExprs___redArg(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateMVarsS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_exfalso(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_preprocessMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFalse(lean_object*);
struct lean_results_1 l_Lean_MVarId_byContra_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_introN(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instInhabitedSymM___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_intros(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getPropHyps(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
uint8_t l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_isPush(lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* lean_io_mono_nanos_now();
lean_object* lean_io_get_num_heartbeats();
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_recordHyp___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_recordHyp___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_recordHyp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_recordHyp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_withFixedInt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_withFixedInt___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_withFixedInt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_withFixedInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits_spec__0___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "System"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Platform"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "numBits"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(244, 7, 92, 194, 164, 177, 167, 52)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(128, 236, 129, 7, 244, 3, 115, 42)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(195, 13, 33, 186, 170, 198, 65, 128)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_findM_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findM_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_getUInt64Value_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_getInt64Value_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ISize"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__2_value),LEAN_SCALAR_PTR_LITERAL(110, 52, 237, 35, 121, 142, 86, 222)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "USize"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__4_value),LEAN_SCALAR_PTR_LITERAL(109, 217, 26, 131, 232, 198, 207, 245)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int64"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__6_value),LEAN_SCALAR_PTR_LITERAL(67, 100, 38, 50, 157, 43, 83, 90)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int32"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__8_value),LEAN_SCALAR_PTR_LITERAL(202, 24, 245, 188, 10, 96, 206, 241)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int16"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__10_value),LEAN_SCALAR_PTR_LITERAL(61, 121, 89, 120, 57, 100, 28, 22)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Int8"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__12_value),LEAN_SCALAR_PTR_LITERAL(17, 171, 155, 218, 43, 77, 1, 67)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt64"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__14_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__14_value),LEAN_SCALAR_PTR_LITERAL(58, 113, 45, 150, 103, 228, 0, 41)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__15_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt32"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__16_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__16_value),LEAN_SCALAR_PTR_LITERAL(98, 192, 58, 241, 186, 14, 255, 186)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__17_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt16"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__18_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__18_value),LEAN_SCALAR_PTR_LITERAL(6, 214, 154, 233, 192, 74, 99, 135)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__19 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__19_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__20 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__20_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__20_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__21 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__21_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__22 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__22_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__22_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__23 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__23_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__24 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__24_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__24_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__25 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__25_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_getBitVecValue_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__26 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__26_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_getUInt8Value_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__27 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__27_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_getUInt16Value_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__28 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__28_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_getUInt32Value_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__29 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__29_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_getInt8Value_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__30 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__30_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_getInt16Value_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__31 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__31_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_getInt32Value_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__32 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__32_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_findM_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findM_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__2_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__2_spec__5___boxed(lean_object**);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__3_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__3_spec__4___boxed(lean_object**);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_recordLocalHyp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_recordLocalHyp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__1___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "`bv_decide` failed to introduce the negated goal"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "Lean.Meta.Tactic.BVDecide.Normalize.CollectHyps"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 114, .m_capacity = 114, .m_length = 113, .m_data = "_private.Lean.Meta.Tactic.BVDecide.Normalize.CollectHyps.0.Lean.Meta.Tactic.BVDecide.Normalize.symByContradiction"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupGrindTarget___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupGrindTarget___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupGrindTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupGrindTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__3___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Collected initial hypotheses"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__7___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4___boxed(lean_object**);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "bv"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__3_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__3_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(139, 41, 106, 94, 234, 34, 111, 146)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__5_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__6;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_recordHyp___redArg(lean_object* v_hyp_1_, lean_object* v_a_2_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; uint8_t v_tag_8_; 
v___x_4_ = lean_st_ref_take(v_a_2_);
v___x_5_ = lean_box(0);
v___x_6_ = lean_array_push(v___x_4_, v_hyp_1_);
v___x_7_ = lean_st_ref_put(v_a_2_, v___x_6_);
v_tag_8_ = 0;
struct lean_results_1 _res = {v___x_5_, v_tag_8_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_recordHyp___redArg___boxed(lean_object* v_hyp_9_, lean_object* v_a_10_, lean_object* v_a_11_){
_start:
{
lean_object* v_res_12_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_recordHyp___redArg(v_hyp_9_, v_a_10_);
v_res_12_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_12_, 0, _res.v0);
}
lean_dec(v_a_10_);
return v_res_12_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_recordHyp(lean_object* v_hyp_13_, lean_object* v_a_14_, lean_object* v_a_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v_a_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; uint8_t v_tag_31_; 
v___x_27_ = lean_st_ref_take(v_a_15_);
v___x_28_ = lean_box(0);
v___x_29_ = lean_array_push(v___x_27_, v_hyp_13_);
v___x_30_ = lean_st_ref_put(v_a_15_, v___x_29_);
v_tag_31_ = 0;
struct lean_results_1 _res = {v___x_28_, v_tag_31_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_recordHyp___boxed(lean_object* v_hyp_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_){
_start:
{
lean_object* v_res_46_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_recordHyp(v_hyp_32_, v_a_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_);
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
lean_dec(v_a_44_);
lean_dec_ref(v_a_43_);
lean_dec(v_a_42_);
lean_dec_ref(v_a_41_);
lean_dec(v_a_40_);
lean_dec_ref(v_a_39_);
lean_dec(v_a_38_);
lean_dec_ref(v_a_37_);
lean_dec(v_a_36_);
lean_dec(v_a_35_);
lean_dec(v_a_34_);
lean_dec_ref(v_a_33_);
return v_res_46_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_withFixedInt___redArg(lean_object* v_x_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_){
_start:
{
uint8_t v_fixedInt_61_; 
v_fixedInt_61_ = lean_ctor_get_uint8(v_a_48_, sizeof(void*)*3 + 6);
if (v_fixedInt_61_ == 0)
{
lean_object* v___x_62_; uint8_t v_tag_63_; 
lean_dec_ref(v_x_47_);
v___x_62_ = lean_box(0);
v_tag_63_ = 0;
struct lean_results_1 _res = {v___x_62_, v_tag_63_};
return _res;
}
else
{
lean_object* v___x_64_; 
lean_inc(v_a_59_);
lean_inc_ref(v_a_58_);
lean_inc(v_a_57_);
lean_inc_ref(v_a_56_);
lean_inc(v_a_55_);
lean_inc_ref(v_a_54_);
lean_inc(v_a_53_);
lean_inc_ref(v_a_52_);
lean_inc(v_a_51_);
lean_inc(v_a_50_);
lean_inc(v_a_49_);
lean_inc_ref(v_a_48_);
v___x_64_ = lean_apply_13(v_x_47_, v_a_48_, v_a_49_, v_a_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_64_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_64_);
lean_dec_ref(v___x_64_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_withFixedInt___redArg___boxed(lean_object* v_x_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_){
_start:
{
lean_object* v_res_79_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_withFixedInt___redArg(v_x_65_, v_a_66_, v_a_67_, v_a_68_, v_a_69_, v_a_70_, v_a_71_, v_a_72_, v_a_73_, v_a_74_, v_a_75_, v_a_76_, v_a_77_);
v_res_79_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_79_, 0, _res.v0);
}
lean_dec(v_a_77_);
lean_dec_ref(v_a_76_);
lean_dec(v_a_75_);
lean_dec_ref(v_a_74_);
lean_dec(v_a_73_);
lean_dec_ref(v_a_72_);
lean_dec(v_a_71_);
lean_dec_ref(v_a_70_);
lean_dec(v_a_69_);
lean_dec(v_a_68_);
lean_dec(v_a_67_);
lean_dec_ref(v_a_66_);
return v_res_79_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_withFixedInt(lean_object* v_00_u03b1_80_, lean_object* v_x_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_){
_start:
{
uint8_t v_fixedInt_95_; 
v_fixedInt_95_ = lean_ctor_get_uint8(v_a_82_, sizeof(void*)*3 + 6);
if (v_fixedInt_95_ == 0)
{
lean_object* v___x_96_; uint8_t v_tag_97_; 
lean_dec_ref(v_x_81_);
v___x_96_ = lean_box(0);
v_tag_97_ = 0;
struct lean_results_1 _res = {v___x_96_, v_tag_97_};
return _res;
}
else
{
lean_object* v___x_98_; 
lean_inc(v_a_93_);
lean_inc_ref(v_a_92_);
lean_inc(v_a_91_);
lean_inc_ref(v_a_90_);
lean_inc(v_a_89_);
lean_inc_ref(v_a_88_);
lean_inc(v_a_87_);
lean_inc_ref(v_a_86_);
lean_inc(v_a_85_);
lean_inc(v_a_84_);
lean_inc(v_a_83_);
lean_inc_ref(v_a_82_);
v___x_98_ = lean_apply_13(v_x_81_, v_a_82_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_98_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_98_);
lean_dec_ref(v___x_98_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_withFixedInt___boxed(lean_object* v_00_u03b1_99_, lean_object* v_x_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_){
_start:
{
lean_object* v_res_114_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_withFixedInt(v_00_u03b1_99_, v_x_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_, v_a_109_, v_a_110_, v_a_111_, v_a_112_);
v_res_114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_114_, 0, _res.v0);
}
lean_dec(v_a_112_);
lean_dec_ref(v_a_111_);
lean_dec(v_a_110_);
lean_dec_ref(v_a_109_);
lean_dec(v_a_108_);
lean_dec_ref(v_a_107_);
lean_dec(v_a_106_);
lean_dec_ref(v_a_105_);
lean_dec(v_a_104_);
lean_dec(v_a_103_);
lean_dec(v_a_102_);
lean_dec_ref(v_a_101_);
return v_res_114_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits_spec__0(lean_object* v_x_115_){
_start:
{
if (!lean_is_scalar(v_x_115_))
{
lean_object* v_head_117_; lean_object* v_tail_118_; uint8_t v___x_119_; 
v_head_117_ = lean_ctor_get(v_x_115_, 0);
v_tail_118_ = lean_ctor_get(v_x_115_, 1);
v___x_119_ = l_Lean_Meta_Sym_isNatValue(v_head_117_);
if (v___x_119_ == 0)
{
v_x_115_ = v_tail_118_;
goto _start;
}
else
{
lean_object* v___x_121_; 
lean_inc(v_head_117_);
v___x_121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_121_, 0, v_head_117_);
return v___x_121_;
}
}
else
{
lean_object* v___x_116_; 
v___x_116_ = lean_box(0);
return v___x_116_;
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits_spec__0___boxed(lean_object* v_x_122_){
_start:
{
lean_object* v_res_123_; 
v_res_123_ = l_List_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits_spec__0(v_x_122_);
lean_dec(v_x_122_);
return v_res_123_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__4(void){
_start:
{
lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; 
v___x_131_ = lean_box(0);
v___x_132_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__3));
v___x_133_ = l_Lean_mkConst(v___x_132_, v___x_131_);
return v___x_133_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg(lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_){
_start:
{
lean_object* v___x_146_; lean_object* v___y_147_; uint8_t v___y_148_; 
v___x_146_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__4, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__4_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___closed__4);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_146_, v_a_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_);
v___y_147_ = _res.v0;
v___y_148_ = _res.v1;
}
if (v___y_148_ == 0)
{
uint8_t v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; uint8_t v___x_152_; 
v___x_149_ = 0;
v___x_150_ = lean_st_ref_get(v_a_135_);
lean_inc(v___y_147_);
v___x_151_ = l_Lean_Meta_Grind_Goal_getEqc(v___x_150_, v___y_147_, v___x_149_);
v___x_152_ = l_List_isEmpty___redArg(v___x_151_);
if (v___x_152_ == 0)
{
lean_object* v___x_153_; 
v___x_153_ = l_List_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits_spec__0(v___x_151_);
lean_dec(v___x_151_);
if (lean_obj_tag(v___x_153_) == 1)
{
lean_object* v_val_154_; lean_object* v___y_155_; uint8_t v___y_156_; 
v_val_154_ = lean_ctor_get(v___x_153_, 0);
lean_inc_n(v_val_154_, 2);
lean_dec_ref_known(v___x_153_, 1);
lean_inc(v___y_147_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___y_147_, v_val_154_, v_a_141_, v_a_142_, v_a_143_, v_a_144_);
v___y_155_ = _res.v0;
v___y_156_ = _res.v1;
}
if (v___y_156_ == 0)
{
lean_object* v___y_157_; uint8_t v___y_158_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___y_155_, v_a_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_);
v___y_157_ = _res.v0;
v___y_158_ = _res.v1;
}
if (v___y_158_ == 0)
{
lean_object* v___x_159_; 
v___x_159_ = lean_grind_mk_eq_proof(v___y_147_, v_val_154_, v_a_135_, v_a_136_, v_a_137_, v_a_138_, v_a_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_);
if (lean_ptr_tag(v___x_159_) == 0)
{
lean_object* v_a_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; uint8_t v_tag_168_; 
v_a_160_ = lean_ctor_get(v___x_159_, 0);
lean_inc(v_a_160_);
lean_dec_ref_known(v___x_159_, 1);
v___x_161_ = lean_box(0);
v___x_162_ = lean_box(4);
v___x_163_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_163_, 0, v___x_161_);
lean_ctor_set(v___x_163_, 1, v___y_157_);
lean_ctor_set(v___x_163_, 2, v_a_160_);
lean_ctor_set(v___x_163_, 3, v___x_162_);
v___x_164_ = lean_st_ref_take(v_a_134_);
v___x_165_ = lean_box(0);
v___x_166_ = lean_array_push(v___x_164_, v___x_163_);
v___x_167_ = lean_st_ref_put(v_a_134_, v___x_166_);
v_tag_168_ = 0;
struct lean_results_1 _res = {v___x_165_, v_tag_168_};
return _res;
}
else
{
lean_object* v_a_169_; uint8_t v_tag_170_; 
lean_dec(v___y_157_);
v_a_169_ = lean_ctor_get(v___x_159_, 0);
lean_inc(v_a_169_);
lean_dec_ref_known(v___x_159_, 1);
v_tag_170_ = 1;
struct lean_results_1 _res = {v_a_169_, v_tag_170_};
return _res;
}
}
else
{
uint8_t v_tag_171_; 
lean_dec(v_val_154_);
lean_dec(v___y_147_);
v_tag_171_ = 1;
struct lean_results_1 _res = {v___y_157_, v_tag_171_};
return _res;
}
}
else
{
uint8_t v_tag_172_; 
lean_dec(v_val_154_);
lean_dec(v___y_147_);
v_tag_172_ = 1;
struct lean_results_1 _res = {v___y_155_, v_tag_172_};
return _res;
}
}
else
{
lean_object* v___x_173_; uint8_t v_tag_174_; 
lean_dec(v___x_153_);
lean_dec(v___y_147_);
v___x_173_ = lean_box(0);
v_tag_174_ = 0;
struct lean_results_1 _res = {v___x_173_, v_tag_174_};
return _res;
}
}
else
{
lean_object* v___x_175_; uint8_t v_tag_176_; 
lean_dec(v___x_151_);
lean_dec(v___y_147_);
v___x_175_ = lean_box(0);
v_tag_176_ = 0;
struct lean_results_1 _res = {v___x_175_, v_tag_176_};
return _res;
}
}
else
{
uint8_t v_tag_177_; 
v_tag_177_ = 1;
struct lean_results_1 _res = {v___y_147_, v_tag_177_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg___boxed(lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_){
_start:
{
lean_object* v_res_190_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg(v_a_178_, v_a_179_, v_a_180_, v_a_181_, v_a_182_, v_a_183_, v_a_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
v_res_190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_190_, 0, _res.v0);
}
lean_dec(v_a_188_);
lean_dec_ref(v_a_187_);
lean_dec(v_a_186_);
lean_dec_ref(v_a_185_);
lean_dec(v_a_184_);
lean_dec_ref(v_a_183_);
lean_dec(v_a_182_);
lean_dec_ref(v_a_181_);
lean_dec(v_a_180_);
lean_dec(v_a_179_);
lean_dec(v_a_178_);
return v_res_190_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits(lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_){
_start:
{
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg(v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_, v_a_202_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___boxed(lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_){
_start:
{
lean_object* v_res_219_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits(v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_, v_a_215_, v_a_216_, v_a_217_);
v_res_219_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_219_, 0, _res.v0);
}
lean_dec(v_a_217_);
lean_dec_ref(v_a_216_);
lean_dec(v_a_215_);
lean_dec_ref(v_a_214_);
lean_dec(v_a_213_);
lean_dec_ref(v_a_212_);
lean_dec(v_a_211_);
lean_dec_ref(v_a_210_);
lean_dec(v_a_209_);
lean_dec(v_a_208_);
lean_dec(v_a_207_);
lean_dec_ref(v_a_206_);
return v_res_219_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType_spec__0___redArg(lean_object* v_getConst_220_, lean_object* v_x_221_){
_start:
{
if (!lean_is_scalar(v_x_221_))
{
lean_object* v_head_223_; lean_object* v_tail_224_; lean_object* v___x_225_; 
v_head_223_ = lean_ctor_get(v_x_221_, 0);
lean_inc_n(v_head_223_, 2);
v_tail_224_ = lean_ctor_get(v_x_221_, 1);
lean_inc(v_tail_224_);
lean_dec_ref_known(v_x_221_, 2);
lean_inc_ref(v_getConst_220_);
v___x_225_ = lean_apply_1(v_getConst_220_, v_head_223_);
if (!lean_is_scalar(v___x_225_))
{
lean_object* v___x_228_; uint8_t v_isShared_229_; uint8_t v_isSharedCheck_233_; 
lean_dec(v_tail_224_);
lean_dec_ref(v_getConst_220_);
v_isSharedCheck_233_ = !lean_is_exclusive(v___x_225_);
if (v_isSharedCheck_233_ == 0)
{
lean_object* v_unused_234_; 
v_unused_234_ = lean_ctor_get(v___x_225_, 0);
lean_dec(v_unused_234_);
v___x_228_ = v___x_225_;
v_isShared_229_ = v_isSharedCheck_233_;
goto v_resetjp_227_;
}
else
{
lean_dec(v___x_225_);
v___x_228_ = lean_box(0);
v_isShared_229_ = v_isSharedCheck_233_;
goto v_resetjp_227_;
}
v_resetjp_227_:
{
lean_object* v___x_231_; 
if (v_isShared_229_ == 0)
{
lean_ctor_set(v___x_228_, 0, v_head_223_);
v___x_231_ = v___x_228_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v_head_223_);
v___x_231_ = v_reuseFailAlloc_232_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
return v___x_231_;
}
}
}
else
{
lean_dec(v_head_223_);
v_x_221_ = v_tail_224_;
goto _start;
}
}
else
{
lean_object* v___x_222_; 
lean_dec_ref(v_getConst_220_);
v___x_222_ = lean_box(0);
return v___x_222_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType___redArg(lean_object* v_default_235_, lean_object* v_getConst_236_, lean_object* v_a_237_){
_start:
{
uint8_t v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_239_ = 0;
v___x_240_ = lean_st_ref_get(v_a_237_);
lean_inc_ref(v_default_235_);
v___x_241_ = l_Lean_Meta_Grind_Goal_getEqc(v___x_240_, v_default_235_, v___x_239_);
v___x_242_ = l_List_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType_spec__0___redArg(v_getConst_236_, v___x_241_);
if (lean_obj_tag(v___x_242_) == 1)
{
uint8_t v_tag_243_; 
lean_dec_ref(v_default_235_);
v_tag_243_ = 0;
struct lean_results_1 _res = {v___x_242_, v_tag_243_};
return _res;
}
else
{
lean_object* v___x_244_; uint8_t v_tag_245_; 
lean_dec(v___x_242_);
v___x_244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_244_, 0, v_default_235_);
v_tag_245_ = 0;
struct lean_results_1 _res = {v___x_244_, v_tag_245_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType___redArg___boxed(lean_object* v_default_246_, lean_object* v_getConst_247_, lean_object* v_a_248_, lean_object* v_a_249_){
_start:
{
lean_object* v_res_250_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType___redArg(v_default_246_, v_getConst_247_, v_a_248_);
v_res_250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_250_, 0, _res.v0);
}
lean_dec(v_a_248_);
return v_res_250_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType(lean_object* v_00_u03b1_251_, lean_object* v_default_252_, lean_object* v_getConst_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_){
_start:
{
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType___redArg(v_default_252_, v_getConst_253_, v_a_256_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType___boxed(lean_object* v_00_u03b1_269_, lean_object* v_default_270_, lean_object* v_getConst_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_){
_start:
{
lean_object* v_res_285_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType(v_00_u03b1_269_, v_default_270_, v_getConst_271_, v_a_272_, v_a_273_, v_a_274_, v_a_275_, v_a_276_, v_a_277_, v_a_278_, v_a_279_, v_a_280_, v_a_281_, v_a_282_, v_a_283_);
v_res_285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_285_, 0, _res.v0);
}
lean_dec(v_a_283_);
lean_dec_ref(v_a_282_);
lean_dec(v_a_281_);
lean_dec_ref(v_a_280_);
lean_dec(v_a_279_);
lean_dec_ref(v_a_278_);
lean_dec(v_a_277_);
lean_dec_ref(v_a_276_);
lean_dec(v_a_275_);
lean_dec(v_a_274_);
lean_dec(v_a_273_);
lean_dec_ref(v_a_272_);
return v_res_285_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType_spec__0(lean_object* v_00_u03b1_286_, lean_object* v_getConst_287_, lean_object* v_x_288_){
_start:
{
lean_object* v___x_289_; 
v___x_289_ = l_List_find_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType_spec__0___redArg(v_getConst_287_, v_x_288_);
return v___x_289_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_findM_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass_spec__0___redArg(lean_object* v_x_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_){
_start:
{
if (!lean_is_scalar(v_x_290_))
{
lean_object* v_head_298_; lean_object* v_tail_299_; lean_object* v___y_300_; uint8_t v___y_301_; 
v_head_298_ = lean_ctor_get(v_x_290_, 0);
lean_inc_n(v_head_298_, 2);
v_tail_299_ = lean_ctor_get(v_x_290_, 1);
lean_inc(v_tail_299_);
lean_dec_ref_known(v_x_290_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp(v_head_298_, v___y_291_, v___y_292_, v___y_293_, v___y_294_);
v___y_300_ = _res.v0;
v___y_301_ = _res.v1;
}
if (v___y_301_ == 0)
{
uint8_t v___x_302_; 
v___x_302_ = lean_unbox(v___y_300_);
lean_dec(v___y_300_);
if (v___x_302_ == 0)
{
lean_dec(v_head_298_);
v_x_290_ = v_tail_299_;
goto _start;
}
else
{
lean_object* v___x_305_; uint8_t v_tag_306_; 
lean_dec(v_tail_299_);
v___x_305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_305_, 0, v_head_298_);
v_tag_306_ = 0;
struct lean_results_1 _res = {v___x_305_, v_tag_306_};
return _res;
}
}
else
{
uint8_t v_tag_307_; 
lean_dec(v_tail_299_);
lean_dec(v_head_298_);
v_tag_307_ = 1;
struct lean_results_1 _res = {v___y_300_, v_tag_307_};
return _res;
}
}
else
{
lean_object* v___x_296_; uint8_t v_tag_297_; 
v___x_296_ = lean_box(0);
v_tag_297_ = 0;
struct lean_results_1 _res = {v___x_296_, v_tag_297_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_findM_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass_spec__0___redArg___boxed(lean_object* v_x_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_){
_start:
{
lean_object* v_res_314_; 
{
struct lean_results_1 _res = l_List_findM_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass_spec__0___redArg(v_x_308_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
v_res_314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_314_, 0, _res.v0);
}
lean_dec(v___y_312_);
lean_dec_ref(v___y_311_);
lean_dec(v___y_310_);
lean_dec_ref(v___y_309_);
return v_res_314_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass(lean_object* v_root_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_){
_start:
{
lean_object* v___y_375_; lean_object* v___y_376_; lean_object* v___y_384_; lean_object* v___y_385_; lean_object* v___y_392_; uint8_t v___y_393_; 
lean_inc_ref(v_root_360_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_inferType(v_root_360_, v_a_367_, v_a_368_, v_a_369_, v_a_370_, v_a_371_, v_a_372_);
v___y_392_ = _res.v0;
v___y_393_ = _res.v1;
}
if (v___y_393_ == 0)
{
lean_object* v___y_395_; lean_object* v___y_396_; lean_object* v___y_397_; lean_object* v___y_398_; lean_object* v___y_399_; lean_object* v___y_400_; lean_object* v___y_401_; lean_object* v___y_402_; lean_object* v___y_403_; lean_object* v___y_404_; lean_object* v___y_405_; lean_object* v___y_406_; lean_object* v___y_424_; uint8_t v___y_425_; 
lean_inc(v___y_392_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v___y_392_, v_a_370_);
v___y_424_ = _res.v0;
v___y_425_ = _res.v1;
}
if (v___y_425_ == 0)
{
lean_object* v___x_426_; lean_object* v___x_427_; uint8_t v___x_428_; 
v___x_426_ = l_Lean_Expr_cleanupAnnotations(v___y_424_);
lean_dec(v___y_424_);
v___x_427_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__3));
v___x_428_ = l_Lean_Expr_isConstOf(v___x_426_, v___x_427_);
if (v___x_428_ == 0)
{
lean_object* v___x_429_; uint8_t v___x_430_; 
v___x_429_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__5));
v___x_430_ = l_Lean_Expr_isConstOf(v___x_426_, v___x_429_);
if (v___x_430_ == 0)
{
lean_object* v___x_431_; uint8_t v___x_432_; 
v___x_431_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__7));
v___x_432_ = l_Lean_Expr_isConstOf(v___x_426_, v___x_431_);
if (v___x_432_ == 0)
{
lean_object* v___x_433_; uint8_t v___x_434_; 
v___x_433_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__9));
v___x_434_ = l_Lean_Expr_isConstOf(v___x_426_, v___x_433_);
if (v___x_434_ == 0)
{
lean_object* v___x_435_; uint8_t v___x_436_; 
v___x_435_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__11));
v___x_436_ = l_Lean_Expr_isConstOf(v___x_426_, v___x_435_);
if (v___x_436_ == 0)
{
lean_object* v___x_437_; uint8_t v___x_438_; 
v___x_437_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__13));
v___x_438_ = l_Lean_Expr_isConstOf(v___x_426_, v___x_437_);
if (v___x_438_ == 0)
{
lean_object* v___x_439_; uint8_t v___x_440_; 
v___x_439_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__15));
v___x_440_ = l_Lean_Expr_isConstOf(v___x_426_, v___x_439_);
if (v___x_440_ == 0)
{
lean_object* v___x_441_; uint8_t v___x_442_; 
v___x_441_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__17));
v___x_442_ = l_Lean_Expr_isConstOf(v___x_426_, v___x_441_);
if (v___x_442_ == 0)
{
lean_object* v___x_443_; uint8_t v___x_444_; 
v___x_443_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__19));
v___x_444_ = l_Lean_Expr_isConstOf(v___x_426_, v___x_443_);
if (v___x_444_ == 0)
{
lean_object* v___x_445_; uint8_t v___x_446_; 
v___x_445_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__21));
v___x_446_ = l_Lean_Expr_isConstOf(v___x_426_, v___x_445_);
if (v___x_446_ == 0)
{
lean_object* v___x_447_; uint8_t v___x_448_; 
v___x_447_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__23));
v___x_448_ = l_Lean_Expr_isConstOf(v___x_426_, v___x_447_);
if (v___x_448_ == 0)
{
uint8_t v___x_449_; 
v___x_449_ = l_Lean_Expr_isApp(v___x_426_);
if (v___x_449_ == 0)
{
lean_dec_ref(v___x_426_);
v___y_395_ = v_a_361_;
v___y_396_ = v_a_362_;
v___y_397_ = v_a_363_;
v___y_398_ = v_a_364_;
v___y_399_ = v_a_365_;
v___y_400_ = v_a_366_;
v___y_401_ = v_a_367_;
v___y_402_ = v_a_368_;
v___y_403_ = v_a_369_;
v___y_404_ = v_a_370_;
v___y_405_ = v_a_371_;
v___y_406_ = v_a_372_;
goto v___jp_394_;
}
else
{
lean_object* v___x_450_; lean_object* v___x_451_; uint8_t v___x_452_; 
v___x_450_ = l_Lean_Expr_appFnCleanup___redArg(v___x_426_);
v___x_451_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__25));
v___x_452_ = l_Lean_Expr_isConstOf(v___x_450_, v___x_451_);
lean_dec_ref(v___x_450_);
if (v___x_452_ == 0)
{
lean_dec_ref(v___x_426_);
v___y_395_ = v_a_361_;
v___y_396_ = v_a_362_;
v___y_397_ = v_a_363_;
v___y_398_ = v_a_364_;
v___y_399_ = v_a_365_;
v___y_400_ = v_a_366_;
v___y_401_ = v_a_367_;
v___y_402_ = v_a_368_;
v___y_403_ = v_a_369_;
v___y_404_ = v_a_370_;
v___y_405_ = v_a_371_;
v___y_406_ = v_a_372_;
goto v___jp_394_;
}
else
{
lean_object* v_arg_453_; uint8_t v___x_454_; 
lean_dec(v___y_392_);
v_arg_453_ = lean_ctor_get(v___x_426_, 1);
lean_inc_ref(v_arg_453_);
lean_dec_ref(v___x_426_);
v___x_454_ = l_Lean_Meta_Sym_isNatValue(v_arg_453_);
lean_dec_ref(v_arg_453_);
if (v___x_454_ == 0)
{
lean_object* v___x_455_; uint8_t v_tag_456_; 
lean_dec_ref(v_root_360_);
v___x_455_ = lean_box(0);
v_tag_456_ = 0;
struct lean_results_1 _res = {v___x_455_, v_tag_456_};
return _res;
}
else
{
lean_object* v___x_457_; 
v___x_457_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__26));
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType___redArg(v_root_360_, v___x_457_, v_a_363_);
}
}
}
}
else
{
lean_object* v___y_460_; uint8_t v___y_461_; 
lean_dec_ref(v___x_426_);
lean_dec(v___y_392_);
lean_inc_ref(v_root_360_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolTrue___redArg(v_root_360_, v_a_363_, v_a_367_, v_a_369_, v_a_370_, v_a_371_, v_a_372_);
v___y_460_ = _res.v0;
v___y_461_ = _res.v1;
}
if (v___y_461_ == 0)
{
uint8_t v___x_462_; 
v___x_462_ = lean_unbox(v___y_460_);
lean_dec(v___y_460_);
if (v___x_462_ == 0)
{
lean_object* v___y_463_; uint8_t v___y_464_; 
lean_inc_ref(v_root_360_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqBoolFalse___redArg(v_root_360_, v_a_363_, v_a_367_, v_a_369_, v_a_370_, v_a_371_, v_a_372_);
v___y_463_ = _res.v0;
v___y_464_ = _res.v1;
}
if (v___y_464_ == 0)
{
uint8_t v___x_465_; 
v___x_465_ = lean_unbox(v___y_463_);
lean_dec(v___y_463_);
if (v___x_465_ == 0)
{
lean_object* v___x_466_; uint8_t v_tag_467_; 
v___x_466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_466_, 0, v_root_360_);
v_tag_467_ = 0;
struct lean_results_1 _res = {v___x_466_, v_tag_467_};
return _res;
}
else
{
lean_object* v___y_468_; uint8_t v___y_469_; 
lean_dec_ref(v_root_360_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolFalseExpr___redArg(v_a_367_);
v___y_468_ = _res.v0;
v___y_469_ = _res.v1;
}
if (v___y_469_ == 0)
{
lean_object* v___x_470_; uint8_t v_tag_471_; 
v___x_470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_470_, 0, v___y_468_);
v_tag_471_ = 0;
struct lean_results_1 _res = {v___x_470_, v_tag_471_};
return _res;
}
else
{
uint8_t v_tag_472_; 
v_tag_472_ = 1;
struct lean_results_1 _res = {v___y_468_, v_tag_472_};
return _res;
}
}
}
else
{
uint8_t v_tag_473_; 
lean_dec_ref(v_root_360_);
v_tag_473_ = 1;
struct lean_results_1 _res = {v___y_463_, v_tag_473_};
return _res;
}
}
else
{
lean_object* v___y_474_; uint8_t v___y_475_; 
lean_dec_ref(v_root_360_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getBoolTrueExpr___redArg(v_a_367_);
v___y_474_ = _res.v0;
v___y_475_ = _res.v1;
}
if (v___y_475_ == 0)
{
lean_object* v___x_476_; uint8_t v_tag_477_; 
v___x_476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_476_, 0, v___y_474_);
v_tag_477_ = 0;
struct lean_results_1 _res = {v___x_476_, v_tag_477_};
return _res;
}
else
{
uint8_t v_tag_478_; 
v_tag_478_ = 1;
struct lean_results_1 _res = {v___y_474_, v_tag_478_};
return _res;
}
}
}
else
{
uint8_t v_tag_479_; 
lean_dec_ref(v_root_360_);
v_tag_479_ = 1;
struct lean_results_1 _res = {v___y_460_, v_tag_479_};
return _res;
}
}
}
else
{
uint8_t v_fixedInt_480_; 
lean_dec_ref(v___x_426_);
lean_dec(v___y_392_);
v_fixedInt_480_ = lean_ctor_get_uint8(v_a_361_, sizeof(void*)*3 + 6);
if (v_fixedInt_480_ == 0)
{
lean_object* v___x_481_; uint8_t v_tag_482_; 
lean_dec_ref(v_root_360_);
v___x_481_ = lean_box(0);
v_tag_482_ = 0;
struct lean_results_1 _res = {v___x_481_, v_tag_482_};
return _res;
}
else
{
lean_object* v___x_483_; 
v___x_483_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__27));
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType___redArg(v_root_360_, v___x_483_, v_a_363_);
}
}
}
else
{
uint8_t v_fixedInt_486_; 
lean_dec_ref(v___x_426_);
lean_dec(v___y_392_);
v_fixedInt_486_ = lean_ctor_get_uint8(v_a_361_, sizeof(void*)*3 + 6);
if (v_fixedInt_486_ == 0)
{
lean_object* v___x_487_; uint8_t v_tag_488_; 
lean_dec_ref(v_root_360_);
v___x_487_ = lean_box(0);
v_tag_488_ = 0;
struct lean_results_1 _res = {v___x_487_, v_tag_488_};
return _res;
}
else
{
lean_object* v___x_489_; 
v___x_489_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__28));
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType___redArg(v_root_360_, v___x_489_, v_a_363_);
}
}
}
else
{
uint8_t v_fixedInt_492_; 
lean_dec_ref(v___x_426_);
lean_dec(v___y_392_);
v_fixedInt_492_ = lean_ctor_get_uint8(v_a_361_, sizeof(void*)*3 + 6);
if (v_fixedInt_492_ == 0)
{
lean_object* v___x_493_; uint8_t v_tag_494_; 
lean_dec_ref(v_root_360_);
v___x_493_ = lean_box(0);
v_tag_494_ = 0;
struct lean_results_1 _res = {v___x_493_, v_tag_494_};
return _res;
}
else
{
lean_object* v___x_495_; 
v___x_495_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__29));
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType___redArg(v_root_360_, v___x_495_, v_a_363_);
}
}
}
else
{
lean_dec_ref(v___x_426_);
lean_dec(v___y_392_);
v___y_375_ = v_a_361_;
v___y_376_ = v_a_363_;
goto v___jp_374_;
}
}
else
{
uint8_t v_fixedInt_498_; 
lean_dec_ref(v___x_426_);
lean_dec(v___y_392_);
v_fixedInt_498_ = lean_ctor_get_uint8(v_a_361_, sizeof(void*)*3 + 6);
if (v_fixedInt_498_ == 0)
{
lean_object* v___x_499_; uint8_t v_tag_500_; 
lean_dec_ref(v_root_360_);
v___x_499_ = lean_box(0);
v_tag_500_ = 0;
struct lean_results_1 _res = {v___x_499_, v_tag_500_};
return _res;
}
else
{
lean_object* v___x_501_; 
v___x_501_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__30));
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType___redArg(v_root_360_, v___x_501_, v_a_363_);
}
}
}
else
{
uint8_t v_fixedInt_504_; 
lean_dec_ref(v___x_426_);
lean_dec(v___y_392_);
v_fixedInt_504_ = lean_ctor_get_uint8(v_a_361_, sizeof(void*)*3 + 6);
if (v_fixedInt_504_ == 0)
{
lean_object* v___x_505_; uint8_t v_tag_506_; 
lean_dec_ref(v_root_360_);
v___x_505_ = lean_box(0);
v_tag_506_ = 0;
struct lean_results_1 _res = {v___x_505_, v_tag_506_};
return _res;
}
else
{
lean_object* v___x_507_; 
v___x_507_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__31));
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType___redArg(v_root_360_, v___x_507_, v_a_363_);
}
}
}
else
{
uint8_t v_fixedInt_510_; 
lean_dec_ref(v___x_426_);
lean_dec(v___y_392_);
v_fixedInt_510_ = lean_ctor_get_uint8(v_a_361_, sizeof(void*)*3 + 6);
if (v_fixedInt_510_ == 0)
{
lean_object* v___x_511_; uint8_t v_tag_512_; 
lean_dec_ref(v_root_360_);
v___x_511_ = lean_box(0);
v_tag_512_ = 0;
struct lean_results_1 _res = {v___x_511_, v_tag_512_};
return _res;
}
else
{
lean_object* v___x_513_; 
v___x_513_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__32));
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType___redArg(v_root_360_, v___x_513_, v_a_363_);
}
}
}
else
{
lean_dec_ref(v___x_426_);
lean_dec(v___y_392_);
v___y_384_ = v_a_361_;
v___y_385_ = v_a_363_;
goto v___jp_383_;
}
}
else
{
lean_dec_ref(v___x_426_);
lean_dec(v___y_392_);
v___y_375_ = v_a_361_;
v___y_376_ = v_a_363_;
goto v___jp_374_;
}
}
else
{
lean_dec_ref(v___x_426_);
lean_dec(v___y_392_);
v___y_384_ = v_a_361_;
v___y_385_ = v_a_363_;
goto v___jp_383_;
}
}
else
{
uint8_t v_tag_516_; 
lean_dec(v___y_392_);
lean_dec_ref(v_root_360_);
v_tag_516_ = 1;
struct lean_results_1 _res = {v___y_424_, v_tag_516_};
return _res;
}
v___jp_394_:
{
lean_object* v___x_407_; 
v___x_407_ = l_Lean_Expr_getAppFn_x27(v___y_392_);
lean_dec(v___y_392_);
if (lean_ptr_tag(v___x_407_) == 4)
{
lean_object* v_declName_408_; lean_object* v___y_409_; uint8_t v___y_410_; 
v_declName_408_ = lean_ctor_get(v___x_407_, 0);
lean_inc(v_declName_408_);
lean_dec_ref_known(v___x_407_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType(v___y_395_, v_declName_408_, v___y_405_, v___y_406_);
v___y_409_ = _res.v0;
v___y_410_ = _res.v1;
}
if (v___y_410_ == 0)
{
uint8_t v___x_411_; 
v___x_411_ = lean_unbox(v___y_409_);
lean_dec(v___y_409_);
if (v___x_411_ == 0)
{
lean_object* v___x_412_; uint8_t v_tag_413_; 
lean_dec_ref(v_root_360_);
v___x_412_ = lean_box(0);
v_tag_413_ = 0;
struct lean_results_1 _res = {v___x_412_, v_tag_413_};
return _res;
}
else
{
uint8_t v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___y_417_; uint8_t v___y_418_; 
v___x_414_ = 0;
v___x_415_ = lean_st_ref_get(v___y_397_);
lean_inc_ref(v_root_360_);
v___x_416_ = l_Lean_Meta_Grind_Goal_getEqc(v___x_415_, v_root_360_, v___x_414_);
{
struct lean_results_1 _res = l_List_findM_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass_spec__0___redArg(v___x_416_, v___y_403_, v___y_404_, v___y_405_, v___y_406_);
v___y_417_ = _res.v0;
v___y_418_ = _res.v1;
}
if (v___y_418_ == 0)
{
if (lean_obj_tag(v___y_417_) == 1)
{
lean_dec_ref(v_root_360_);
struct lean_results_1 _res = {v___y_417_, v___y_418_};
return _res;
}
else
{
lean_object* v___x_419_; uint8_t v_tag_420_; 
lean_dec(v___y_417_);
v___x_419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_419_, 0, v_root_360_);
v_tag_420_ = 0;
struct lean_results_1 _res = {v___x_419_, v_tag_420_};
return _res;
}
}
else
{
lean_dec_ref(v_root_360_);
struct lean_results_1 _res = {v___y_417_, v___y_418_};
return _res;
}
}
}
else
{
uint8_t v_tag_421_; 
lean_dec_ref(v_root_360_);
v_tag_421_ = 1;
struct lean_results_1 _res = {v___y_409_, v_tag_421_};
return _res;
}
}
else
{
lean_object* v___x_422_; uint8_t v_tag_423_; 
lean_dec_ref(v___x_407_);
lean_dec_ref(v_root_360_);
v___x_422_ = lean_box(0);
v_tag_423_ = 0;
struct lean_results_1 _res = {v___x_422_, v_tag_423_};
return _res;
}
}
}
else
{
uint8_t v_tag_517_; 
lean_dec_ref(v_root_360_);
v_tag_517_ = 1;
struct lean_results_1 _res = {v___y_392_, v_tag_517_};
return _res;
}
v___jp_374_:
{
uint8_t v_fixedInt_377_; 
v_fixedInt_377_ = lean_ctor_get_uint8(v___y_375_, sizeof(void*)*3 + 6);
if (v_fixedInt_377_ == 0)
{
lean_object* v___x_378_; uint8_t v_tag_379_; 
lean_dec_ref(v_root_360_);
v___x_378_ = lean_box(0);
v_tag_379_ = 0;
struct lean_results_1 _res = {v___x_378_, v_tag_379_};
return _res;
}
else
{
lean_object* v___x_380_; 
v___x_380_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__0));
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType___redArg(v_root_360_, v___x_380_, v___y_376_);
}
}
v___jp_383_:
{
uint8_t v_fixedInt_386_; 
v_fixedInt_386_ = lean_ctor_get_uint8(v___y_384_, sizeof(void*)*3 + 6);
if (v_fixedInt_386_ == 0)
{
lean_object* v___x_387_; uint8_t v_tag_388_; 
lean_dec_ref(v_root_360_);
v___x_387_ = lean_box(0);
v_tag_388_ = 0;
struct lean_results_1 _res = {v___x_387_, v_tag_388_};
return _res;
}
else
{
lean_object* v___x_389_; 
v___x_389_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___closed__1));
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_handleEqcWithConstType___redArg(v_root_360_, v___x_389_, v___y_385_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass___boxed(lean_object* v_root_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_){
_start:
{
lean_object* v_res_532_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass(v_root_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_, v_a_530_);
v_res_532_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_532_, 0, _res.v0);
}
lean_dec(v_a_530_);
lean_dec_ref(v_a_529_);
lean_dec(v_a_528_);
lean_dec_ref(v_a_527_);
lean_dec(v_a_526_);
lean_dec_ref(v_a_525_);
lean_dec(v_a_524_);
lean_dec_ref(v_a_523_);
lean_dec(v_a_522_);
lean_dec(v_a_521_);
lean_dec(v_a_520_);
lean_dec_ref(v_a_519_);
return v_res_532_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_findM_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass_spec__0(lean_object* v_x_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_){
_start:
{
return l_List_findM_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass_spec__0___redArg(v_x_533_, v___y_542_, v___y_543_, v___y_544_, v___y_545_);
}
}
LEAN_EXPORT lean_object* l_List_findM_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass_spec__0___boxed(lean_object* v_x_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_){
_start:
{
lean_object* v_res_563_; 
{
struct lean_results_1 _res = l_List_findM_x3f___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass_spec__0(v_x_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_);
v_res_563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_563_, 0, _res.v0);
}
lean_dec(v___y_561_);
lean_dec_ref(v___y_560_);
lean_dec(v___y_559_);
lean_dec_ref(v___y_558_);
lean_dec(v___y_557_);
lean_dec_ref(v___y_556_);
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
return v_res_563_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__0___redArg(lean_object* v_val_564_, uint8_t v___y_565_, lean_object* v_as_x27_566_, lean_object* v_b_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_){
_start:
{
if (!lean_is_scalar(v_as_x27_566_))
{
lean_object* v_head_581_; lean_object* v_tail_582_; lean_object* v___x_583_; lean_object* v___y_585_; lean_object* v___y_586_; lean_object* v___y_587_; lean_object* v___y_588_; lean_object* v___y_589_; lean_object* v___y_590_; lean_object* v___y_591_; lean_object* v___y_592_; lean_object* v___y_593_; lean_object* v___y_594_; lean_object* v___y_595_; uint8_t v___x_614_; 
v_head_581_ = lean_ctor_get(v_as_x27_566_, 0);
v_tail_582_ = lean_ctor_get(v_as_x27_566_, 1);
v___x_583_ = lean_box(0);
v___x_614_ = lean_expr_eqv(v_head_581_, v_val_564_);
if (v___x_614_ == 0)
{
if (v___y_565_ == 0)
{
lean_object* v___y_615_; uint8_t v___y_616_; 
lean_inc_ref(v_val_564_);
lean_inc(v_head_581_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v_head_581_, v_val_564_, v___y_575_, v___y_576_, v___y_577_, v___y_578_);
v___y_615_ = _res.v0;
v___y_616_ = _res.v1;
}
if (v___y_616_ == 0)
{
uint8_t v___x_617_; 
v___x_617_ = lean_unbox(v___y_615_);
lean_dec(v___y_615_);
if (v___x_617_ == 0)
{
v_as_x27_566_ = v_tail_582_;
v_b_567_ = v___x_583_;
goto _start;
}
else
{
v___y_585_ = v___y_568_;
v___y_586_ = v___y_569_;
v___y_587_ = v___y_570_;
v___y_588_ = v___y_571_;
v___y_589_ = v___y_572_;
v___y_590_ = v___y_573_;
v___y_591_ = v___y_574_;
v___y_592_ = v___y_575_;
v___y_593_ = v___y_576_;
v___y_594_ = v___y_577_;
v___y_595_ = v___y_578_;
goto v___jp_584_;
}
}
else
{
uint8_t v_tag_620_; 
lean_dec_ref(v_val_564_);
v_tag_620_ = 1;
struct lean_results_1 _res = {v___y_615_, v_tag_620_};
return _res;
}
}
else
{
v___y_585_ = v___y_568_;
v___y_586_ = v___y_569_;
v___y_587_ = v___y_570_;
v___y_588_ = v___y_571_;
v___y_589_ = v___y_572_;
v___y_590_ = v___y_573_;
v___y_591_ = v___y_574_;
v___y_592_ = v___y_575_;
v___y_593_ = v___y_576_;
v___y_594_ = v___y_577_;
v___y_595_ = v___y_578_;
goto v___jp_584_;
}
}
else
{
v_as_x27_566_ = v_tail_582_;
v_b_567_ = v___x_583_;
goto _start;
}
v___jp_584_:
{
lean_object* v___y_596_; uint8_t v___y_597_; 
lean_inc_ref(v_val_564_);
lean_inc(v_head_581_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_head_581_, v_val_564_, v___y_592_, v___y_593_, v___y_594_, v___y_595_);
v___y_596_ = _res.v0;
v___y_597_ = _res.v1;
}
if (v___y_597_ == 0)
{
lean_object* v___y_598_; uint8_t v___y_599_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___y_596_, v___y_590_, v___y_591_, v___y_592_, v___y_593_, v___y_594_, v___y_595_);
v___y_598_ = _res.v0;
v___y_599_ = _res.v1;
}
if (v___y_599_ == 0)
{
lean_object* v___x_600_; 
lean_inc_ref(v_val_564_);
lean_inc(v_head_581_);
v___x_600_ = lean_grind_mk_eq_proof(v_head_581_, v_val_564_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_, v___y_591_, v___y_592_, v___y_593_, v___y_594_, v___y_595_);
if (lean_ptr_tag(v___x_600_) == 0)
{
lean_object* v_a_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; 
v_a_601_ = lean_ctor_get(v___x_600_, 0);
lean_inc(v_a_601_);
lean_dec_ref_known(v___x_600_, 1);
v___x_602_ = lean_box(0);
v___x_603_ = lean_box(4);
v___x_604_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_604_, 0, v___x_602_);
lean_ctor_set(v___x_604_, 1, v___y_598_);
lean_ctor_set(v___x_604_, 2, v_a_601_);
lean_ctor_set(v___x_604_, 3, v___x_603_);
v___x_605_ = lean_st_ref_take(v___y_585_);
v___x_606_ = lean_array_push(v___x_605_, v___x_604_);
v___x_607_ = lean_st_ref_put(v___y_585_, v___x_606_);
v_as_x27_566_ = v_tail_582_;
v_b_567_ = v___x_583_;
goto _start;
}
else
{
lean_object* v_a_610_; uint8_t v_tag_611_; 
lean_dec(v___y_598_);
lean_dec_ref(v_val_564_);
v_a_610_ = lean_ctor_get(v___x_600_, 0);
lean_inc(v_a_610_);
lean_dec_ref_known(v___x_600_, 1);
v_tag_611_ = 1;
struct lean_results_1 _res = {v_a_610_, v_tag_611_};
return _res;
}
}
else
{
uint8_t v_tag_612_; 
lean_dec_ref(v_val_564_);
v_tag_612_ = 1;
struct lean_results_1 _res = {v___y_598_, v_tag_612_};
return _res;
}
}
else
{
uint8_t v_tag_613_; 
lean_dec_ref(v_val_564_);
v_tag_613_ = 1;
struct lean_results_1 _res = {v___y_596_, v_tag_613_};
return _res;
}
}
}
else
{
uint8_t v_tag_580_; 
lean_dec_ref(v_val_564_);
v_tag_580_ = 0;
struct lean_results_1 _res = {v_b_567_, v_tag_580_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__0___redArg___boxed(lean_object* v_val_623_, lean_object* v___y_624_, lean_object* v_as_x27_625_, lean_object* v_b_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_){
_start:
{
uint8_t v___y_37848__boxed_639_; lean_object* v_res_640_; 
v___y_37848__boxed_639_ = lean_unbox(v___y_624_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__0___redArg(v_val_623_, v___y_37848__boxed_639_, v_as_x27_625_, v_b_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_, v___y_637_);
v_res_640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_640_, 0, _res.v0);
}
lean_dec(v___y_637_);
lean_dec_ref(v___y_636_);
lean_dec(v___y_635_);
lean_dec_ref(v___y_634_);
lean_dec(v___y_633_);
lean_dec_ref(v___y_632_);
lean_dec(v___y_631_);
lean_dec_ref(v___y_630_);
lean_dec(v___y_629_);
lean_dec(v___y_628_);
lean_dec(v___y_627_);
lean_dec(v_as_x27_625_);
return v_res_640_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__2_spec__5(lean_object* v_as_641_, size_t v_sz_642_, size_t v_i_643_, lean_object* v_b_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_){
_start:
{
uint8_t v___x_658_; 
v___x_658_ = lean_usize_dec_lt(v_i_643_, v_sz_642_);
if (v___x_658_ == 0)
{
uint8_t v_tag_659_; 
v_tag_659_ = 0;
struct lean_results_1 _res = {v_b_644_, v_tag_659_};
return _res;
}
else
{
lean_object* v___x_660_; lean_object* v_a_662_; lean_object* v___x_668_; lean_object* v_a_669_; lean_object* v___x_670_; lean_object* v___y_671_; uint8_t v___y_672_; 
lean_dec_ref(v_b_644_);
v___x_660_ = lean_box(0);
v___x_668_ = lean_box(0);
v_a_669_ = lean_array_uget_borrowed(v_as_641_, v_i_643_);
v___x_670_ = lean_st_ref_get(v___y_647_);
lean_inc(v_a_669_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_670_, v_a_669_, v___y_653_, v___y_654_, v___y_655_, v___y_656_);
v___y_671_ = _res.v0;
v___y_672_ = _res.v1;
}
lean_dec(v___x_670_);
if (v___y_672_ == 0)
{
uint8_t v___x_673_; 
v___x_673_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_671_);
if (v___x_673_ == 0)
{
lean_dec(v___y_671_);
v_a_662_ = v___x_668_;
goto v___jp_661_;
}
else
{
lean_object* v___y_674_; uint8_t v___y_675_; 
lean_inc(v_a_669_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass(v_a_669_, v___y_645_, v___y_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_, v___y_651_, v___y_652_, v___y_653_, v___y_654_, v___y_655_, v___y_656_);
v___y_674_ = _res.v0;
v___y_675_ = _res.v1;
}
if (v___y_675_ == 0)
{
if (lean_obj_tag(v___y_674_) == 1)
{
lean_object* v_val_676_; uint8_t v___y_678_; uint8_t v_heqProofs_685_; 
v_val_676_ = lean_ctor_get(v___y_674_, 0);
lean_inc(v_val_676_);
lean_dec_ref_known(v___y_674_, 1);
v_heqProofs_685_ = lean_ctor_get_uint8(v___y_671_, sizeof(void*)*12 + 4);
lean_dec(v___y_671_);
if (v_heqProofs_685_ == 0)
{
v___y_678_ = v___x_673_;
goto v___jp_677_;
}
else
{
uint8_t v___x_686_; 
v___x_686_ = 0;
v___y_678_ = v___x_686_;
goto v___jp_677_;
}
v___jp_677_:
{
uint8_t v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___y_682_; uint8_t v___y_683_; 
v___x_679_ = 0;
v___x_680_ = lean_st_ref_get(v___y_647_);
lean_inc(v_a_669_);
v___x_681_ = l_Lean_Meta_Grind_Goal_getEqc(v___x_680_, v_a_669_, v___x_679_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__0___redArg(v_val_676_, v___y_678_, v___x_681_, v___x_668_, v___y_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_, v___y_651_, v___y_652_, v___y_653_, v___y_654_, v___y_655_, v___y_656_);
v___y_682_ = _res.v0;
v___y_683_ = _res.v1;
}
lean_dec(v___x_681_);
if (v___y_683_ == 0)
{
lean_dec(v___y_682_);
v_a_662_ = v___x_668_;
goto v___jp_661_;
}
else
{
uint8_t v_tag_684_; 
v_tag_684_ = 1;
struct lean_results_1 _res = {v___y_682_, v_tag_684_};
return _res;
}
}
}
else
{
lean_dec(v___y_674_);
lean_dec(v___y_671_);
v_a_662_ = v___x_668_;
goto v___jp_661_;
}
}
else
{
uint8_t v_tag_687_; 
lean_dec(v___y_671_);
v_tag_687_ = 1;
struct lean_results_1 _res = {v___y_674_, v_tag_687_};
return _res;
}
}
}
else
{
uint8_t v_tag_688_; 
v_tag_688_ = 1;
struct lean_results_1 _res = {v___y_671_, v_tag_688_};
return _res;
}
v___jp_661_:
{
lean_object* v___x_663_; size_t v___x_664_; size_t v___x_665_; 
v___x_663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_663_, 0, v___x_660_);
lean_ctor_set(v___x_663_, 1, v_a_662_);
v___x_664_ = ((size_t)1ULL);
v___x_665_ = lean_usize_add(v_i_643_, v___x_664_);
v_i_643_ = v___x_665_;
v_b_644_ = v___x_663_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__2_spec__5___boxed(lean_object** _args){
lean_object* v_as_689_ = _args[0];
lean_object* v_sz_690_ = _args[1];
lean_object* v_i_691_ = _args[2];
lean_object* v_b_692_ = _args[3];
lean_object* v___y_693_ = _args[4];
lean_object* v___y_694_ = _args[5];
lean_object* v___y_695_ = _args[6];
lean_object* v___y_696_ = _args[7];
lean_object* v___y_697_ = _args[8];
lean_object* v___y_698_ = _args[9];
lean_object* v___y_699_ = _args[10];
lean_object* v___y_700_ = _args[11];
lean_object* v___y_701_ = _args[12];
lean_object* v___y_702_ = _args[13];
lean_object* v___y_703_ = _args[14];
lean_object* v___y_704_ = _args[15];
lean_object* v___y_705_ = _args[16];
_start:
{
size_t v_sz_boxed_706_; size_t v_i_boxed_707_; lean_object* v_res_708_; 
v_sz_boxed_706_ = lean_unbox_usize(v_sz_690_);
lean_dec(v_sz_690_);
v_i_boxed_707_ = lean_unbox_usize(v_i_691_);
lean_dec(v_i_691_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__2_spec__5(v_as_689_, v_sz_boxed_706_, v_i_boxed_707_, v_b_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_, v___y_697_, v___y_698_, v___y_699_, v___y_700_, v___y_701_, v___y_702_, v___y_703_, v___y_704_);
v_res_708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_708_, 0, _res.v0);
}
lean_dec(v___y_704_);
lean_dec_ref(v___y_703_);
lean_dec(v___y_702_);
lean_dec_ref(v___y_701_);
lean_dec(v___y_700_);
lean_dec_ref(v___y_699_);
lean_dec(v___y_698_);
lean_dec_ref(v___y_697_);
lean_dec(v___y_696_);
lean_dec(v___y_695_);
lean_dec(v___y_694_);
lean_dec_ref(v___y_693_);
lean_dec_ref(v_as_689_);
return v_res_708_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__2(lean_object* v_as_712_, size_t v_sz_713_, size_t v_i_714_, lean_object* v_b_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_){
_start:
{
uint8_t v___x_729_; 
v___x_729_ = lean_usize_dec_lt(v_i_714_, v_sz_713_);
if (v___x_729_ == 0)
{
uint8_t v_tag_730_; 
v_tag_730_ = 0;
struct lean_results_1 _res = {v_b_715_, v_tag_730_};
return _res;
}
else
{
lean_object* v___x_731_; lean_object* v_a_738_; lean_object* v___x_739_; lean_object* v___y_740_; uint8_t v___y_741_; 
lean_dec_ref(v_b_715_);
v___x_731_ = lean_box(0);
v_a_738_ = lean_array_uget_borrowed(v_as_712_, v_i_714_);
v___x_739_ = lean_st_ref_get(v___y_718_);
lean_inc(v_a_738_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_739_, v_a_738_, v___y_724_, v___y_725_, v___y_726_, v___y_727_);
v___y_740_ = _res.v0;
v___y_741_ = _res.v1;
}
lean_dec(v___x_739_);
if (v___y_741_ == 0)
{
uint8_t v___x_742_; 
v___x_742_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_740_);
if (v___x_742_ == 0)
{
lean_dec(v___y_740_);
goto v___jp_732_;
}
else
{
lean_object* v___y_743_; uint8_t v___y_744_; 
lean_inc(v_a_738_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass(v_a_738_, v___y_716_, v___y_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_);
v___y_743_ = _res.v0;
v___y_744_ = _res.v1;
}
if (v___y_744_ == 0)
{
if (lean_obj_tag(v___y_743_) == 1)
{
lean_object* v_val_745_; uint8_t v___y_747_; uint8_t v_heqProofs_754_; 
v_val_745_ = lean_ctor_get(v___y_743_, 0);
lean_inc(v_val_745_);
lean_dec_ref_known(v___y_743_, 1);
v_heqProofs_754_ = lean_ctor_get_uint8(v___y_740_, sizeof(void*)*12 + 4);
lean_dec(v___y_740_);
if (v_heqProofs_754_ == 0)
{
v___y_747_ = v___x_742_;
goto v___jp_746_;
}
else
{
uint8_t v___x_755_; 
v___x_755_ = 0;
v___y_747_ = v___x_755_;
goto v___jp_746_;
}
v___jp_746_:
{
uint8_t v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___y_751_; uint8_t v___y_752_; 
v___x_748_ = 0;
v___x_749_ = lean_st_ref_get(v___y_718_);
lean_inc(v_a_738_);
v___x_750_ = l_Lean_Meta_Grind_Goal_getEqc(v___x_749_, v_a_738_, v___x_748_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__0___redArg(v_val_745_, v___y_747_, v___x_750_, v___x_731_, v___y_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_);
v___y_751_ = _res.v0;
v___y_752_ = _res.v1;
}
lean_dec(v___x_750_);
if (v___y_752_ == 0)
{
lean_dec(v___y_751_);
goto v___jp_732_;
}
else
{
uint8_t v_tag_753_; 
v_tag_753_ = 1;
struct lean_results_1 _res = {v___y_751_, v_tag_753_};
return _res;
}
}
}
else
{
lean_dec(v___y_743_);
lean_dec(v___y_740_);
goto v___jp_732_;
}
}
else
{
uint8_t v_tag_756_; 
lean_dec(v___y_740_);
v_tag_756_ = 1;
struct lean_results_1 _res = {v___y_743_, v_tag_756_};
return _res;
}
}
}
else
{
uint8_t v_tag_757_; 
v_tag_757_ = 1;
struct lean_results_1 _res = {v___y_740_, v_tag_757_};
return _res;
}
v___jp_732_:
{
lean_object* v___x_733_; size_t v___x_734_; size_t v___x_735_; 
v___x_733_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__2___closed__0));
v___x_734_ = ((size_t)1ULL);
v___x_735_ = lean_usize_add(v_i_714_, v___x_734_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__2_spec__5(v_as_712_, v_sz_713_, v___x_735_, v___x_733_, v___y_716_, v___y_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__2___boxed(lean_object** _args){
lean_object* v_as_758_ = _args[0];
lean_object* v_sz_759_ = _args[1];
lean_object* v_i_760_ = _args[2];
lean_object* v_b_761_ = _args[3];
lean_object* v___y_762_ = _args[4];
lean_object* v___y_763_ = _args[5];
lean_object* v___y_764_ = _args[6];
lean_object* v___y_765_ = _args[7];
lean_object* v___y_766_ = _args[8];
lean_object* v___y_767_ = _args[9];
lean_object* v___y_768_ = _args[10];
lean_object* v___y_769_ = _args[11];
lean_object* v___y_770_ = _args[12];
lean_object* v___y_771_ = _args[13];
lean_object* v___y_772_ = _args[14];
lean_object* v___y_773_ = _args[15];
lean_object* v___y_774_ = _args[16];
_start:
{
size_t v_sz_boxed_775_; size_t v_i_boxed_776_; lean_object* v_res_777_; 
v_sz_boxed_775_ = lean_unbox_usize(v_sz_759_);
lean_dec(v_sz_759_);
v_i_boxed_776_ = lean_unbox_usize(v_i_760_);
lean_dec(v_i_760_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__2(v_as_758_, v_sz_boxed_775_, v_i_boxed_776_, v_b_761_, v___y_762_, v___y_763_, v___y_764_, v___y_765_, v___y_766_, v___y_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_, v___y_772_, v___y_773_);
v_res_777_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_777_, 0, _res.v0);
}
lean_dec(v___y_773_);
lean_dec_ref(v___y_772_);
lean_dec(v___y_771_);
lean_dec_ref(v___y_770_);
lean_dec(v___y_769_);
lean_dec_ref(v___y_768_);
lean_dec(v___y_767_);
lean_dec_ref(v___y_766_);
lean_dec(v___y_765_);
lean_dec(v___y_764_);
lean_dec(v___y_763_);
lean_dec_ref(v___y_762_);
lean_dec_ref(v_as_758_);
return v_res_777_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__3_spec__4(lean_object* v_as_778_, size_t v_sz_779_, size_t v_i_780_, lean_object* v_b_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_){
_start:
{
uint8_t v___x_795_; 
v___x_795_ = lean_usize_dec_lt(v_i_780_, v_sz_779_);
if (v___x_795_ == 0)
{
uint8_t v_tag_796_; 
v_tag_796_ = 0;
struct lean_results_1 _res = {v_b_781_, v_tag_796_};
return _res;
}
else
{
lean_object* v___x_797_; lean_object* v_a_799_; lean_object* v___x_805_; lean_object* v_a_806_; lean_object* v___x_807_; lean_object* v___y_808_; uint8_t v___y_809_; 
lean_dec_ref(v_b_781_);
v___x_797_ = lean_box(0);
v___x_805_ = lean_box(0);
v_a_806_ = lean_array_uget_borrowed(v_as_778_, v_i_780_);
v___x_807_ = lean_st_ref_get(v___y_784_);
lean_inc(v_a_806_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_807_, v_a_806_, v___y_790_, v___y_791_, v___y_792_, v___y_793_);
v___y_808_ = _res.v0;
v___y_809_ = _res.v1;
}
lean_dec(v___x_807_);
if (v___y_809_ == 0)
{
uint8_t v___x_810_; 
v___x_810_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_808_);
if (v___x_810_ == 0)
{
lean_dec(v___y_808_);
v_a_799_ = v___x_805_;
goto v___jp_798_;
}
else
{
lean_object* v___y_811_; uint8_t v___y_812_; 
lean_inc(v_a_806_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass(v_a_806_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_);
v___y_811_ = _res.v0;
v___y_812_ = _res.v1;
}
if (v___y_812_ == 0)
{
if (lean_obj_tag(v___y_811_) == 1)
{
lean_object* v_val_813_; uint8_t v___y_815_; uint8_t v_heqProofs_822_; 
v_val_813_ = lean_ctor_get(v___y_811_, 0);
lean_inc(v_val_813_);
lean_dec_ref_known(v___y_811_, 1);
v_heqProofs_822_ = lean_ctor_get_uint8(v___y_808_, sizeof(void*)*12 + 4);
lean_dec(v___y_808_);
if (v_heqProofs_822_ == 0)
{
v___y_815_ = v___x_810_;
goto v___jp_814_;
}
else
{
uint8_t v___x_823_; 
v___x_823_ = 0;
v___y_815_ = v___x_823_;
goto v___jp_814_;
}
v___jp_814_:
{
uint8_t v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___y_819_; uint8_t v___y_820_; 
v___x_816_ = 0;
v___x_817_ = lean_st_ref_get(v___y_784_);
lean_inc(v_a_806_);
v___x_818_ = l_Lean_Meta_Grind_Goal_getEqc(v___x_817_, v_a_806_, v___x_816_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__0___redArg(v_val_813_, v___y_815_, v___x_818_, v___x_805_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_);
v___y_819_ = _res.v0;
v___y_820_ = _res.v1;
}
lean_dec(v___x_818_);
if (v___y_820_ == 0)
{
lean_dec(v___y_819_);
v_a_799_ = v___x_805_;
goto v___jp_798_;
}
else
{
uint8_t v_tag_821_; 
v_tag_821_ = 1;
struct lean_results_1 _res = {v___y_819_, v_tag_821_};
return _res;
}
}
}
else
{
lean_dec(v___y_811_);
lean_dec(v___y_808_);
v_a_799_ = v___x_805_;
goto v___jp_798_;
}
}
else
{
uint8_t v_tag_824_; 
lean_dec(v___y_808_);
v_tag_824_ = 1;
struct lean_results_1 _res = {v___y_811_, v_tag_824_};
return _res;
}
}
}
else
{
uint8_t v_tag_825_; 
v_tag_825_ = 1;
struct lean_results_1 _res = {v___y_808_, v_tag_825_};
return _res;
}
v___jp_798_:
{
lean_object* v___x_800_; size_t v___x_801_; size_t v___x_802_; 
v___x_800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_800_, 0, v___x_797_);
lean_ctor_set(v___x_800_, 1, v_a_799_);
v___x_801_ = ((size_t)1ULL);
v___x_802_ = lean_usize_add(v_i_780_, v___x_801_);
v_i_780_ = v___x_802_;
v_b_781_ = v___x_800_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__3_spec__4___boxed(lean_object** _args){
lean_object* v_as_826_ = _args[0];
lean_object* v_sz_827_ = _args[1];
lean_object* v_i_828_ = _args[2];
lean_object* v_b_829_ = _args[3];
lean_object* v___y_830_ = _args[4];
lean_object* v___y_831_ = _args[5];
lean_object* v___y_832_ = _args[6];
lean_object* v___y_833_ = _args[7];
lean_object* v___y_834_ = _args[8];
lean_object* v___y_835_ = _args[9];
lean_object* v___y_836_ = _args[10];
lean_object* v___y_837_ = _args[11];
lean_object* v___y_838_ = _args[12];
lean_object* v___y_839_ = _args[13];
lean_object* v___y_840_ = _args[14];
lean_object* v___y_841_ = _args[15];
lean_object* v___y_842_ = _args[16];
_start:
{
size_t v_sz_boxed_843_; size_t v_i_boxed_844_; lean_object* v_res_845_; 
v_sz_boxed_843_ = lean_unbox_usize(v_sz_827_);
lean_dec(v_sz_827_);
v_i_boxed_844_ = lean_unbox_usize(v_i_828_);
lean_dec(v_i_828_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__3_spec__4(v_as_826_, v_sz_boxed_843_, v_i_boxed_844_, v_b_829_, v___y_830_, v___y_831_, v___y_832_, v___y_833_, v___y_834_, v___y_835_, v___y_836_, v___y_837_, v___y_838_, v___y_839_, v___y_840_, v___y_841_);
v_res_845_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_845_, 0, _res.v0);
}
lean_dec(v___y_841_);
lean_dec_ref(v___y_840_);
lean_dec(v___y_839_);
lean_dec_ref(v___y_838_);
lean_dec(v___y_837_);
lean_dec_ref(v___y_836_);
lean_dec(v___y_835_);
lean_dec_ref(v___y_834_);
lean_dec(v___y_833_);
lean_dec(v___y_832_);
lean_dec(v___y_831_);
lean_dec_ref(v___y_830_);
lean_dec_ref(v_as_826_);
return v_res_845_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__3(lean_object* v_as_849_, size_t v_sz_850_, size_t v_i_851_, lean_object* v_b_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_){
_start:
{
uint8_t v___x_866_; 
v___x_866_ = lean_usize_dec_lt(v_i_851_, v_sz_850_);
if (v___x_866_ == 0)
{
uint8_t v_tag_867_; 
v_tag_867_ = 0;
struct lean_results_1 _res = {v_b_852_, v_tag_867_};
return _res;
}
else
{
lean_object* v___x_868_; lean_object* v_a_875_; lean_object* v___x_876_; lean_object* v___y_877_; uint8_t v___y_878_; 
lean_dec_ref(v_b_852_);
v___x_868_ = lean_box(0);
v_a_875_ = lean_array_uget_borrowed(v_as_849_, v_i_851_);
v___x_876_ = lean_st_ref_get(v___y_855_);
lean_inc(v_a_875_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_876_, v_a_875_, v___y_861_, v___y_862_, v___y_863_, v___y_864_);
v___y_877_ = _res.v0;
v___y_878_ = _res.v1;
}
lean_dec(v___x_876_);
if (v___y_878_ == 0)
{
uint8_t v___x_879_; 
v___x_879_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_877_);
if (v___x_879_ == 0)
{
lean_dec(v___y_877_);
goto v___jp_869_;
}
else
{
lean_object* v___y_880_; uint8_t v___y_881_; 
lean_inc(v_a_875_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_analyzeClass(v_a_875_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_, v___y_861_, v___y_862_, v___y_863_, v___y_864_);
v___y_880_ = _res.v0;
v___y_881_ = _res.v1;
}
if (v___y_881_ == 0)
{
if (lean_obj_tag(v___y_880_) == 1)
{
lean_object* v_val_882_; uint8_t v___y_884_; uint8_t v_heqProofs_891_; 
v_val_882_ = lean_ctor_get(v___y_880_, 0);
lean_inc(v_val_882_);
lean_dec_ref_known(v___y_880_, 1);
v_heqProofs_891_ = lean_ctor_get_uint8(v___y_877_, sizeof(void*)*12 + 4);
lean_dec(v___y_877_);
if (v_heqProofs_891_ == 0)
{
v___y_884_ = v___x_879_;
goto v___jp_883_;
}
else
{
uint8_t v___x_892_; 
v___x_892_ = 0;
v___y_884_ = v___x_892_;
goto v___jp_883_;
}
v___jp_883_:
{
uint8_t v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___y_888_; uint8_t v___y_889_; 
v___x_885_ = 0;
v___x_886_ = lean_st_ref_get(v___y_855_);
lean_inc(v_a_875_);
v___x_887_ = l_Lean_Meta_Grind_Goal_getEqc(v___x_886_, v_a_875_, v___x_885_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__0___redArg(v_val_882_, v___y_884_, v___x_887_, v___x_868_, v___y_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_, v___y_861_, v___y_862_, v___y_863_, v___y_864_);
v___y_888_ = _res.v0;
v___y_889_ = _res.v1;
}
lean_dec(v___x_887_);
if (v___y_889_ == 0)
{
lean_dec(v___y_888_);
goto v___jp_869_;
}
else
{
uint8_t v_tag_890_; 
v_tag_890_ = 1;
struct lean_results_1 _res = {v___y_888_, v_tag_890_};
return _res;
}
}
}
else
{
lean_dec(v___y_880_);
lean_dec(v___y_877_);
goto v___jp_869_;
}
}
else
{
uint8_t v_tag_893_; 
lean_dec(v___y_877_);
v_tag_893_ = 1;
struct lean_results_1 _res = {v___y_880_, v_tag_893_};
return _res;
}
}
}
else
{
uint8_t v_tag_894_; 
v_tag_894_ = 1;
struct lean_results_1 _res = {v___y_877_, v_tag_894_};
return _res;
}
v___jp_869_:
{
lean_object* v___x_870_; size_t v___x_871_; size_t v___x_872_; 
v___x_870_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__3___closed__0));
v___x_871_ = ((size_t)1ULL);
v___x_872_ = lean_usize_add(v_i_851_, v___x_871_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__3_spec__4(v_as_849_, v_sz_850_, v___x_872_, v___x_870_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_, v___y_861_, v___y_862_, v___y_863_, v___y_864_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__3___boxed(lean_object** _args){
lean_object* v_as_895_ = _args[0];
lean_object* v_sz_896_ = _args[1];
lean_object* v_i_897_ = _args[2];
lean_object* v_b_898_ = _args[3];
lean_object* v___y_899_ = _args[4];
lean_object* v___y_900_ = _args[5];
lean_object* v___y_901_ = _args[6];
lean_object* v___y_902_ = _args[7];
lean_object* v___y_903_ = _args[8];
lean_object* v___y_904_ = _args[9];
lean_object* v___y_905_ = _args[10];
lean_object* v___y_906_ = _args[11];
lean_object* v___y_907_ = _args[12];
lean_object* v___y_908_ = _args[13];
lean_object* v___y_909_ = _args[14];
lean_object* v___y_910_ = _args[15];
lean_object* v___y_911_ = _args[16];
_start:
{
size_t v_sz_boxed_912_; size_t v_i_boxed_913_; lean_object* v_res_914_; 
v_sz_boxed_912_ = lean_unbox_usize(v_sz_896_);
lean_dec(v_sz_896_);
v_i_boxed_913_ = lean_unbox_usize(v_i_897_);
lean_dec(v_i_897_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__3(v_as_895_, v_sz_boxed_912_, v_i_boxed_913_, v_b_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_);
v_res_914_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_914_, 0, _res.v0);
}
lean_dec(v___y_910_);
lean_dec_ref(v___y_909_);
lean_dec(v___y_908_);
lean_dec_ref(v___y_907_);
lean_dec(v___y_906_);
lean_dec_ref(v___y_905_);
lean_dec(v___y_904_);
lean_dec_ref(v___y_903_);
lean_dec(v___y_902_);
lean_dec(v___y_901_);
lean_dec(v___y_900_);
lean_dec_ref(v___y_899_);
lean_dec_ref(v_as_895_);
return v_res_914_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1(lean_object* v_init_915_, lean_object* v_n_916_, lean_object* v_b_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_){
_start:
{
if (lean_ptr_tag(v_n_916_) == 0)
{
lean_object* v_cs_931_; lean_object* v___x_932_; lean_object* v___x_933_; size_t v_sz_934_; size_t v___x_935_; lean_object* v___y_936_; uint8_t v___y_937_; 
v_cs_931_ = lean_ctor_get(v_n_916_, 0);
v___x_932_ = lean_box(0);
v___x_933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_933_, 0, v___x_932_);
lean_ctor_set(v___x_933_, 1, v_b_917_);
v_sz_934_ = lean_array_size(v_cs_931_);
v___x_935_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__2(v_init_915_, v_cs_931_, v_sz_934_, v___x_935_, v___x_933_, v___y_918_, v___y_919_, v___y_920_, v___y_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_, v___y_929_);
v___y_936_ = _res.v0;
v___y_937_ = _res.v1;
}
if (v___y_937_ == 0)
{
lean_object* v_fst_938_; 
v_fst_938_ = lean_ctor_get(v___y_936_, 0);
if (!lean_is_scalar(v_fst_938_))
{
lean_object* v_val_942_; uint8_t v_tag_943_; 
lean_inc_ref(v_fst_938_);
lean_dec(v___y_936_);
v_val_942_ = lean_ctor_get(v_fst_938_, 0);
lean_inc(v_val_942_);
lean_dec_ref_known(v_fst_938_, 1);
v_tag_943_ = 0;
struct lean_results_1 _res = {v_val_942_, v_tag_943_};
return _res;
}
else
{
lean_object* v_snd_939_; lean_object* v___x_940_; uint8_t v_tag_941_; 
v_snd_939_ = lean_ctor_get(v___y_936_, 1);
lean_inc(v_snd_939_);
lean_dec(v___y_936_);
v___x_940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_940_, 0, v_snd_939_);
v_tag_941_ = 0;
struct lean_results_1 _res = {v___x_940_, v_tag_941_};
return _res;
}
}
else
{
uint8_t v_tag_944_; 
v_tag_944_ = 1;
struct lean_results_1 _res = {v___y_936_, v_tag_944_};
return _res;
}
}
else
{
lean_object* v_vs_945_; lean_object* v___x_946_; lean_object* v___x_947_; size_t v_sz_948_; size_t v___x_949_; lean_object* v___y_950_; uint8_t v___y_951_; 
v_vs_945_ = lean_ctor_get(v_n_916_, 0);
v___x_946_ = lean_box(0);
v___x_947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_947_, 0, v___x_946_);
lean_ctor_set(v___x_947_, 1, v_b_917_);
v_sz_948_ = lean_array_size(v_vs_945_);
v___x_949_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__3(v_vs_945_, v_sz_948_, v___x_949_, v___x_947_, v___y_918_, v___y_919_, v___y_920_, v___y_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_, v___y_929_);
v___y_950_ = _res.v0;
v___y_951_ = _res.v1;
}
if (v___y_951_ == 0)
{
lean_object* v_fst_952_; 
v_fst_952_ = lean_ctor_get(v___y_950_, 0);
if (!lean_is_scalar(v_fst_952_))
{
lean_object* v_val_956_; uint8_t v_tag_957_; 
lean_inc_ref(v_fst_952_);
lean_dec(v___y_950_);
v_val_956_ = lean_ctor_get(v_fst_952_, 0);
lean_inc(v_val_956_);
lean_dec_ref_known(v_fst_952_, 1);
v_tag_957_ = 0;
struct lean_results_1 _res = {v_val_956_, v_tag_957_};
return _res;
}
else
{
lean_object* v_snd_953_; lean_object* v___x_954_; uint8_t v_tag_955_; 
v_snd_953_ = lean_ctor_get(v___y_950_, 1);
lean_inc(v_snd_953_);
lean_dec(v___y_950_);
v___x_954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_954_, 0, v_snd_953_);
v_tag_955_ = 0;
struct lean_results_1 _res = {v___x_954_, v_tag_955_};
return _res;
}
}
else
{
uint8_t v_tag_958_; 
v_tag_958_ = 1;
struct lean_results_1 _res = {v___y_950_, v_tag_958_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__2(lean_object* v_init_959_, lean_object* v_as_960_, size_t v_sz_961_, size_t v_i_962_, lean_object* v_b_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_){
_start:
{
uint8_t v___x_977_; 
v___x_977_ = lean_usize_dec_lt(v_i_962_, v_sz_961_);
if (v___x_977_ == 0)
{
uint8_t v_tag_978_; 
v_tag_978_ = 0;
struct lean_results_1 _res = {v_b_963_, v_tag_978_};
return _res;
}
else
{
lean_object* v_snd_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_1001_; 
v_snd_979_ = lean_ctor_get(v_b_963_, 1);
v_isSharedCheck_1001_ = !lean_is_exclusive(v_b_963_);
if (v_isSharedCheck_1001_ == 0)
{
lean_object* v_unused_1002_; 
v_unused_1002_ = lean_ctor_get(v_b_963_, 0);
lean_dec(v_unused_1002_);
v___x_981_ = v_b_963_;
v_isShared_982_ = v_isSharedCheck_1001_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_snd_979_);
lean_dec(v_b_963_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_1001_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_983_; lean_object* v_a_984_; lean_object* v___y_985_; uint8_t v___y_986_; 
v___x_983_ = lean_box(0);
v_a_984_ = lean_array_uget_borrowed(v_as_960_, v_i_962_);
lean_inc(v_snd_979_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1(v_init_959_, v_a_984_, v_snd_979_, v___y_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_, v___y_969_, v___y_970_, v___y_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_);
v___y_985_ = _res.v0;
v___y_986_ = _res.v1;
}
if (v___y_986_ == 0)
{
if (lean_obj_tag(v___y_985_) == 0)
{
lean_object* v___x_987_; lean_object* v___x_989_; 
v___x_987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_987_, 0, v___y_985_);
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 0, v___x_987_);
v___x_989_ = v___x_981_;
goto v_reusejp_988_;
}
else
{
lean_object* v_reuseFailAlloc_991_; 
v_reuseFailAlloc_991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_991_, 0, v___x_987_);
lean_ctor_set(v_reuseFailAlloc_991_, 1, v_snd_979_);
v___x_989_ = v_reuseFailAlloc_991_;
goto v_reusejp_988_;
}
v_reusejp_988_:
{
uint8_t v_tag_990_; 
v_tag_990_ = 0;
struct lean_results_1 _res = {v___x_989_, v_tag_990_};
return _res;
}
}
else
{
lean_object* v_a_992_; lean_object* v___x_994_; 
lean_dec(v_snd_979_);
v_a_992_ = lean_ctor_get(v___y_985_, 0);
lean_inc(v_a_992_);
lean_dec_ref_known(v___y_985_, 1);
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 1, v_a_992_);
lean_ctor_set(v___x_981_, 0, v___x_983_);
v___x_994_ = v___x_981_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_999_; 
v_reuseFailAlloc_999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_999_, 0, v___x_983_);
lean_ctor_set(v_reuseFailAlloc_999_, 1, v_a_992_);
v___x_994_ = v_reuseFailAlloc_999_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
size_t v___x_995_; size_t v___x_996_; 
v___x_995_ = ((size_t)1ULL);
v___x_996_ = lean_usize_add(v_i_962_, v___x_995_);
v_i_962_ = v___x_996_;
v_b_963_ = v___x_994_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1000_; 
lean_del_object(v___x_981_);
lean_dec(v_snd_979_);
v_tag_1000_ = 1;
struct lean_results_1 _res = {v___y_985_, v_tag_1000_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__2___boxed(lean_object** _args){
lean_object* v_init_1003_ = _args[0];
lean_object* v_as_1004_ = _args[1];
lean_object* v_sz_1005_ = _args[2];
lean_object* v_i_1006_ = _args[3];
lean_object* v_b_1007_ = _args[4];
lean_object* v___y_1008_ = _args[5];
lean_object* v___y_1009_ = _args[6];
lean_object* v___y_1010_ = _args[7];
lean_object* v___y_1011_ = _args[8];
lean_object* v___y_1012_ = _args[9];
lean_object* v___y_1013_ = _args[10];
lean_object* v___y_1014_ = _args[11];
lean_object* v___y_1015_ = _args[12];
lean_object* v___y_1016_ = _args[13];
lean_object* v___y_1017_ = _args[14];
lean_object* v___y_1018_ = _args[15];
lean_object* v___y_1019_ = _args[16];
lean_object* v___y_1020_ = _args[17];
_start:
{
size_t v_sz_boxed_1021_; size_t v_i_boxed_1022_; lean_object* v_res_1023_; 
v_sz_boxed_1021_ = lean_unbox_usize(v_sz_1005_);
lean_dec(v_sz_1005_);
v_i_boxed_1022_ = lean_unbox_usize(v_i_1006_);
lean_dec(v_i_1006_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1_spec__2(v_init_1003_, v_as_1004_, v_sz_boxed_1021_, v_i_boxed_1022_, v_b_1007_, v___y_1008_, v___y_1009_, v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_);
v_res_1023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1023_, 0, _res.v0);
}
lean_dec(v___y_1019_);
lean_dec_ref(v___y_1018_);
lean_dec(v___y_1017_);
lean_dec_ref(v___y_1016_);
lean_dec(v___y_1015_);
lean_dec_ref(v___y_1014_);
lean_dec(v___y_1013_);
lean_dec_ref(v___y_1012_);
lean_dec(v___y_1011_);
lean_dec(v___y_1010_);
lean_dec(v___y_1009_);
lean_dec_ref(v___y_1008_);
lean_dec_ref(v_as_1004_);
return v_res_1023_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1___boxed(lean_object* v_init_1024_, lean_object* v_n_1025_, lean_object* v_b_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_){
_start:
{
lean_object* v_res_1040_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1(v_init_1024_, v_n_1025_, v_b_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_);
v_res_1040_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1040_, 0, _res.v0);
}
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
lean_dec(v___y_1036_);
lean_dec_ref(v___y_1035_);
lean_dec(v___y_1034_);
lean_dec_ref(v___y_1033_);
lean_dec(v___y_1032_);
lean_dec_ref(v___y_1031_);
lean_dec(v___y_1030_);
lean_dec(v___y_1029_);
lean_dec(v___y_1028_);
lean_dec_ref(v___y_1027_);
lean_dec_ref(v_n_1025_);
return v_res_1040_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1(lean_object* v_t_1041_, lean_object* v_init_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_){
_start:
{
lean_object* v_root_1056_; lean_object* v_tail_1057_; lean_object* v___y_1058_; uint8_t v___y_1059_; 
v_root_1056_ = lean_ctor_get(v_t_1041_, 0);
v_tail_1057_ = lean_ctor_get(v_t_1041_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__1(v_init_1042_, v_root_1056_, v_init_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_);
v___y_1058_ = _res.v0;
v___y_1059_ = _res.v1;
}
if (v___y_1059_ == 0)
{
if (lean_obj_tag(v___y_1058_) == 0)
{
lean_object* v_a_1060_; uint8_t v_tag_1061_; 
v_a_1060_ = lean_ctor_get(v___y_1058_, 0);
lean_inc(v_a_1060_);
lean_dec_ref_known(v___y_1058_, 1);
v_tag_1061_ = 0;
struct lean_results_1 _res = {v_a_1060_, v_tag_1061_};
return _res;
}
else
{
lean_object* v_a_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; size_t v_sz_1065_; size_t v___x_1066_; lean_object* v___y_1067_; uint8_t v___y_1068_; 
v_a_1062_ = lean_ctor_get(v___y_1058_, 0);
lean_inc(v_a_1062_);
lean_dec_ref_known(v___y_1058_, 1);
v___x_1063_ = lean_box(0);
v___x_1064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1063_);
lean_ctor_set(v___x_1064_, 1, v_a_1062_);
v_sz_1065_ = lean_array_size(v_tail_1057_);
v___x_1066_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1_spec__2(v_tail_1057_, v_sz_1065_, v___x_1066_, v___x_1064_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_);
v___y_1067_ = _res.v0;
v___y_1068_ = _res.v1;
}
if (v___y_1068_ == 0)
{
lean_object* v_fst_1069_; 
v_fst_1069_ = lean_ctor_get(v___y_1067_, 0);
if (!lean_is_scalar(v_fst_1069_))
{
lean_object* v_val_1072_; uint8_t v_tag_1073_; 
lean_inc_ref(v_fst_1069_);
lean_dec(v___y_1067_);
v_val_1072_ = lean_ctor_get(v_fst_1069_, 0);
lean_inc(v_val_1072_);
lean_dec_ref_known(v_fst_1069_, 1);
v_tag_1073_ = 0;
struct lean_results_1 _res = {v_val_1072_, v_tag_1073_};
return _res;
}
else
{
lean_object* v_snd_1070_; uint8_t v_tag_1071_; 
v_snd_1070_ = lean_ctor_get(v___y_1067_, 1);
lean_inc(v_snd_1070_);
lean_dec(v___y_1067_);
v_tag_1071_ = 0;
struct lean_results_1 _res = {v_snd_1070_, v_tag_1071_};
return _res;
}
}
else
{
uint8_t v_tag_1074_; 
v_tag_1074_ = 1;
struct lean_results_1 _res = {v___y_1067_, v_tag_1074_};
return _res;
}
}
}
else
{
uint8_t v_tag_1075_; 
v_tag_1075_ = 1;
struct lean_results_1 _res = {v___y_1058_, v_tag_1075_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1___boxed(lean_object* v_t_1076_, lean_object* v_init_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_){
_start:
{
lean_object* v_res_1091_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1(v_t_1076_, v_init_1077_, v___y_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_);
v_res_1091_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1091_, 0, _res.v0);
}
lean_dec(v___y_1089_);
lean_dec_ref(v___y_1088_);
lean_dec(v___y_1087_);
lean_dec_ref(v___y_1086_);
lean_dec(v___y_1085_);
lean_dec_ref(v___y_1084_);
lean_dec(v___y_1083_);
lean_dec_ref(v___y_1082_);
lean_dec(v___y_1081_);
lean_dec(v___y_1080_);
lean_dec(v___y_1079_);
lean_dec_ref(v___y_1078_);
lean_dec_ref(v_t_1076_);
return v_res_1091_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities(lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_){
_start:
{
lean_object* v___y_1105_; uint8_t v___y_1106_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getExprs___redArg(v_a_1094_);
v___y_1105_ = _res.v0;
v___y_1106_ = _res.v1;
}
if (v___y_1106_ == 0)
{
lean_object* v___x_1107_; lean_object* v___y_1108_; uint8_t v___y_1109_; 
v___x_1107_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__1(v___y_1105_, v___x_1107_, v_a_1092_, v_a_1093_, v_a_1094_, v_a_1095_, v_a_1096_, v_a_1097_, v_a_1098_, v_a_1099_, v_a_1100_, v_a_1101_, v_a_1102_, v_a_1103_);
v___y_1108_ = _res.v0;
v___y_1109_ = _res.v1;
}
lean_dec(v___y_1105_);
if (v___y_1109_ == 0)
{
uint8_t v_tag_1110_; 
lean_dec(v___y_1108_);
v_tag_1110_ = 0;
struct lean_results_1 _res = {v___x_1107_, v_tag_1110_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1108_, v___y_1109_};
return _res;
}
}
else
{
uint8_t v_tag_1111_; 
v_tag_1111_ = 1;
struct lean_results_1 _res = {v___y_1105_, v_tag_1111_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities___boxed(lean_object* v_a_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_, lean_object* v_a_1122_, lean_object* v_a_1123_, lean_object* v_a_1124_){
_start:
{
lean_object* v_res_1125_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities(v_a_1112_, v_a_1113_, v_a_1114_, v_a_1115_, v_a_1116_, v_a_1117_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
v_res_1125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1125_, 0, _res.v0);
}
lean_dec(v_a_1123_);
lean_dec_ref(v_a_1122_);
lean_dec(v_a_1121_);
lean_dec_ref(v_a_1120_);
lean_dec(v_a_1119_);
lean_dec_ref(v_a_1118_);
lean_dec(v_a_1117_);
lean_dec_ref(v_a_1116_);
lean_dec(v_a_1115_);
lean_dec(v_a_1114_);
lean_dec(v_a_1113_);
lean_dec_ref(v_a_1112_);
return v_res_1125_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__0(lean_object* v_val_1126_, uint8_t v___y_1127_, lean_object* v_as_1128_, lean_object* v_as_x27_1129_, lean_object* v_b_1130_, lean_object* v_a_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__0___redArg(v_val_1126_, v___y_1127_, v_as_x27_1129_, v_b_1130_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__0___boxed(lean_object** _args){
lean_object* v_val_1147_ = _args[0];
lean_object* v___y_1148_ = _args[1];
lean_object* v_as_1149_ = _args[2];
lean_object* v_as_x27_1150_ = _args[3];
lean_object* v_b_1151_ = _args[4];
lean_object* v_a_1152_ = _args[5];
lean_object* v___y_1153_ = _args[6];
lean_object* v___y_1154_ = _args[7];
lean_object* v___y_1155_ = _args[8];
lean_object* v___y_1156_ = _args[9];
lean_object* v___y_1157_ = _args[10];
lean_object* v___y_1158_ = _args[11];
lean_object* v___y_1159_ = _args[12];
lean_object* v___y_1160_ = _args[13];
lean_object* v___y_1161_ = _args[14];
lean_object* v___y_1162_ = _args[15];
lean_object* v___y_1163_ = _args[16];
lean_object* v___y_1164_ = _args[17];
lean_object* v___y_1165_ = _args[18];
_start:
{
uint8_t v___y_38713__boxed_1166_; lean_object* v_res_1167_; 
v___y_38713__boxed_1166_ = lean_unbox(v___y_1148_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities_spec__0(v_val_1147_, v___y_38713__boxed_1166_, v_as_1149_, v_as_x27_1150_, v_b_1151_, v_a_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_);
v_res_1167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1167_, 0, _res.v0);
}
lean_dec(v___y_1164_);
lean_dec_ref(v___y_1163_);
lean_dec(v___y_1162_);
lean_dec_ref(v___y_1161_);
lean_dec(v___y_1160_);
lean_dec_ref(v___y_1159_);
lean_dec(v___y_1158_);
lean_dec_ref(v___y_1157_);
lean_dec(v___y_1156_);
lean_dec(v___y_1155_);
lean_dec(v___y_1154_);
lean_dec_ref(v___y_1153_);
lean_dec(v_as_x27_1150_);
lean_dec(v_as_1149_);
return v_res_1167_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse_spec__0___redArg(lean_object* v_a_1168_, lean_object* v_as_x27_1169_, lean_object* v_b_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_){
_start:
{
if (!lean_is_scalar(v_as_x27_1169_))
{
lean_object* v_head_1184_; lean_object* v_tail_1185_; lean_object* v___x_1186_; uint8_t v___x_1187_; 
v_head_1184_ = lean_ctor_get(v_as_x27_1169_, 0);
v_tail_1185_ = lean_ctor_get(v_as_x27_1169_, 1);
v___x_1186_ = lean_box(0);
v___x_1187_ = lean_expr_eqv(v_head_1184_, v_a_1168_);
if (v___x_1187_ == 0)
{
lean_object* v___x_1188_; lean_object* v___y_1189_; uint8_t v___y_1190_; 
lean_inc(v_head_1184_);
v___x_1188_ = l_Lean_mkNot(v_head_1184_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___x_1188_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_);
v___y_1189_ = _res.v0;
v___y_1190_ = _res.v1;
}
if (v___y_1190_ == 0)
{
lean_object* v___y_1191_; uint8_t v___y_1192_; 
lean_inc(v_head_1184_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_head_1184_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_);
v___y_1191_ = _res.v0;
v___y_1192_ = _res.v1;
}
if (v___y_1192_ == 0)
{
lean_object* v___y_1193_; uint8_t v___y_1194_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkOfEqFalse(v___y_1191_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_);
v___y_1193_ = _res.v0;
v___y_1194_ = _res.v1;
}
if (v___y_1194_ == 0)
{
lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; 
v___x_1195_ = lean_box(0);
v___x_1196_ = lean_box(4);
v___x_1197_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1197_, 0, v___x_1195_);
lean_ctor_set(v___x_1197_, 1, v___y_1189_);
lean_ctor_set(v___x_1197_, 2, v___y_1193_);
lean_ctor_set(v___x_1197_, 3, v___x_1196_);
v___x_1198_ = lean_st_ref_take(v___y_1171_);
v___x_1199_ = lean_array_push(v___x_1198_, v___x_1197_);
v___x_1200_ = lean_st_ref_put(v___y_1171_, v___x_1199_);
v_as_x27_1169_ = v_tail_1185_;
v_b_1170_ = v___x_1186_;
goto _start;
}
else
{
uint8_t v_tag_1203_; 
lean_dec(v___y_1189_);
v_tag_1203_ = 1;
struct lean_results_1 _res = {v___y_1193_, v_tag_1203_};
return _res;
}
}
else
{
uint8_t v_tag_1204_; 
lean_dec(v___y_1189_);
v_tag_1204_ = 1;
struct lean_results_1 _res = {v___y_1191_, v_tag_1204_};
return _res;
}
}
else
{
uint8_t v_tag_1205_; 
v_tag_1205_ = 1;
struct lean_results_1 _res = {v___y_1189_, v_tag_1205_};
return _res;
}
}
else
{
v_as_x27_1169_ = v_tail_1185_;
v_b_1170_ = v___x_1186_;
goto _start;
}
}
else
{
uint8_t v_tag_1183_; 
v_tag_1183_ = 0;
struct lean_results_1 _res = {v_b_1170_, v_tag_1183_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse_spec__0___redArg___boxed(lean_object* v_a_1208_, lean_object* v_as_x27_1209_, lean_object* v_b_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_){
_start:
{
lean_object* v_res_1223_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse_spec__0___redArg(v_a_1208_, v_as_x27_1209_, v_b_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_);
v_res_1223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1223_, 0, _res.v0);
}
lean_dec(v___y_1221_);
lean_dec_ref(v___y_1220_);
lean_dec(v___y_1219_);
lean_dec_ref(v___y_1218_);
lean_dec(v___y_1217_);
lean_dec_ref(v___y_1216_);
lean_dec(v___y_1215_);
lean_dec_ref(v___y_1214_);
lean_dec(v___y_1213_);
lean_dec(v___y_1212_);
lean_dec(v___y_1211_);
lean_dec(v_as_x27_1209_);
lean_dec_ref(v_a_1208_);
return v_res_1223_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse(lean_object* v_a_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_, lean_object* v_a_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_){
_start:
{
lean_object* v___y_1237_; uint8_t v___y_1238_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_1230_);
v___y_1237_ = _res.v0;
v___y_1238_ = _res.v1;
}
if (v___y_1238_ == 0)
{
uint8_t v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___y_1243_; uint8_t v___y_1244_; 
v___x_1239_ = 0;
v___x_1240_ = lean_st_ref_get(v_a_1226_);
lean_inc(v___y_1237_);
v___x_1241_ = l_Lean_Meta_Grind_Goal_getEqc(v___x_1240_, v___y_1237_, v___x_1239_);
v___x_1242_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse_spec__0___redArg(v___y_1237_, v___x_1241_, v___x_1242_, v_a_1225_, v_a_1226_, v_a_1227_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_, v_a_1232_, v_a_1233_, v_a_1234_, v_a_1235_);
v___y_1243_ = _res.v0;
v___y_1244_ = _res.v1;
}
lean_dec(v___x_1241_);
lean_dec(v___y_1237_);
if (v___y_1244_ == 0)
{
uint8_t v_tag_1245_; 
lean_dec(v___y_1243_);
v_tag_1245_ = 0;
struct lean_results_1 _res = {v___x_1242_, v_tag_1245_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1243_, v___y_1244_};
return _res;
}
}
else
{
uint8_t v_tag_1246_; 
v_tag_1246_ = 1;
struct lean_results_1 _res = {v___y_1237_, v_tag_1246_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse___boxed(lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_){
_start:
{
lean_object* v_res_1260_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse(v_a_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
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
lean_dec(v_a_1248_);
lean_dec_ref(v_a_1247_);
return v_res_1260_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse_spec__0(lean_object* v_a_1261_, lean_object* v_as_1262_, lean_object* v_as_x27_1263_, lean_object* v_b_1264_, lean_object* v_a_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse_spec__0___redArg(v_a_1261_, v_as_x27_1263_, v_b_1264_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse_spec__0___boxed(lean_object** _args){
lean_object* v_a_1281_ = _args[0];
lean_object* v_as_1282_ = _args[1];
lean_object* v_as_x27_1283_ = _args[2];
lean_object* v_b_1284_ = _args[3];
lean_object* v_a_1285_ = _args[4];
lean_object* v___y_1286_ = _args[5];
lean_object* v___y_1287_ = _args[6];
lean_object* v___y_1288_ = _args[7];
lean_object* v___y_1289_ = _args[8];
lean_object* v___y_1290_ = _args[9];
lean_object* v___y_1291_ = _args[10];
lean_object* v___y_1292_ = _args[11];
lean_object* v___y_1293_ = _args[12];
lean_object* v___y_1294_ = _args[13];
lean_object* v___y_1295_ = _args[14];
lean_object* v___y_1296_ = _args[15];
lean_object* v___y_1297_ = _args[16];
lean_object* v___y_1298_ = _args[17];
_start:
{
lean_object* v_res_1299_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse_spec__0(v_a_1281_, v_as_1282_, v_as_x27_1283_, v_b_1284_, v_a_1285_, v___y_1286_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_);
v_res_1299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1299_, 0, _res.v0);
}
lean_dec(v___y_1297_);
lean_dec_ref(v___y_1296_);
lean_dec(v___y_1295_);
lean_dec_ref(v___y_1294_);
lean_dec(v___y_1293_);
lean_dec_ref(v___y_1292_);
lean_dec(v___y_1291_);
lean_dec_ref(v___y_1290_);
lean_dec(v___y_1289_);
lean_dec(v___y_1288_);
lean_dec(v___y_1287_);
lean_dec_ref(v___y_1286_);
lean_dec(v_as_x27_1283_);
lean_dec(v_as_1282_);
lean_dec_ref(v_a_1281_);
return v_res_1299_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue_spec__0___redArg(lean_object* v_a_1300_, lean_object* v_as_x27_1301_, lean_object* v_b_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_){
_start:
{
if (!lean_is_scalar(v_as_x27_1301_))
{
lean_object* v_head_1316_; lean_object* v_tail_1317_; lean_object* v___x_1318_; uint8_t v___x_1319_; 
v_head_1316_ = lean_ctor_get(v_as_x27_1301_, 0);
v_tail_1317_ = lean_ctor_get(v_as_x27_1301_, 1);
v___x_1318_ = lean_box(0);
v___x_1319_ = lean_expr_eqv(v_head_1316_, v_a_1300_);
if (v___x_1319_ == 0)
{
lean_object* v___y_1320_; uint8_t v___y_1321_; 
lean_inc(v_head_1316_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_head_1316_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_);
v___y_1320_ = _res.v0;
v___y_1321_ = _res.v1;
}
if (v___y_1321_ == 0)
{
lean_object* v___y_1322_; uint8_t v___y_1323_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkOfEqTrue(v___y_1320_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_);
v___y_1322_ = _res.v0;
v___y_1323_ = _res.v1;
}
if (v___y_1323_ == 0)
{
lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1324_ = lean_box(0);
v___x_1325_ = lean_box(4);
lean_inc(v_head_1316_);
v___x_1326_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1326_, 0, v___x_1324_);
lean_ctor_set(v___x_1326_, 1, v_head_1316_);
lean_ctor_set(v___x_1326_, 2, v___y_1322_);
lean_ctor_set(v___x_1326_, 3, v___x_1325_);
v___x_1327_ = lean_st_ref_take(v___y_1303_);
v___x_1328_ = lean_array_push(v___x_1327_, v___x_1326_);
v___x_1329_ = lean_st_ref_put(v___y_1303_, v___x_1328_);
v_as_x27_1301_ = v_tail_1317_;
v_b_1302_ = v___x_1318_;
goto _start;
}
else
{
uint8_t v_tag_1332_; 
v_tag_1332_ = 1;
struct lean_results_1 _res = {v___y_1322_, v_tag_1332_};
return _res;
}
}
else
{
uint8_t v_tag_1333_; 
v_tag_1333_ = 1;
struct lean_results_1 _res = {v___y_1320_, v_tag_1333_};
return _res;
}
}
else
{
v_as_x27_1301_ = v_tail_1317_;
v_b_1302_ = v___x_1318_;
goto _start;
}
}
else
{
uint8_t v_tag_1315_; 
v_tag_1315_ = 0;
struct lean_results_1 _res = {v_b_1302_, v_tag_1315_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue_spec__0___redArg___boxed(lean_object* v_a_1336_, lean_object* v_as_x27_1337_, lean_object* v_b_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_){
_start:
{
lean_object* v_res_1351_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue_spec__0___redArg(v_a_1336_, v_as_x27_1337_, v_b_1338_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_);
v_res_1351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1351_, 0, _res.v0);
}
lean_dec(v___y_1349_);
lean_dec_ref(v___y_1348_);
lean_dec(v___y_1347_);
lean_dec_ref(v___y_1346_);
lean_dec(v___y_1345_);
lean_dec_ref(v___y_1344_);
lean_dec(v___y_1343_);
lean_dec_ref(v___y_1342_);
lean_dec(v___y_1341_);
lean_dec(v___y_1340_);
lean_dec(v___y_1339_);
lean_dec(v_as_x27_1337_);
lean_dec_ref(v_a_1336_);
return v_res_1351_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue(lean_object* v_a_1352_, lean_object* v_a_1353_, lean_object* v_a_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_){
_start:
{
lean_object* v___y_1365_; uint8_t v___y_1366_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_1358_);
v___y_1365_ = _res.v0;
v___y_1366_ = _res.v1;
}
if (v___y_1366_ == 0)
{
uint8_t v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___y_1371_; uint8_t v___y_1372_; 
v___x_1367_ = 0;
v___x_1368_ = lean_st_ref_get(v_a_1354_);
lean_inc(v___y_1365_);
v___x_1369_ = l_Lean_Meta_Grind_Goal_getEqc(v___x_1368_, v___y_1365_, v___x_1367_);
v___x_1370_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue_spec__0___redArg(v___y_1365_, v___x_1369_, v___x_1370_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_, v_a_1359_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_);
v___y_1371_ = _res.v0;
v___y_1372_ = _res.v1;
}
lean_dec(v___x_1369_);
lean_dec(v___y_1365_);
if (v___y_1372_ == 0)
{
uint8_t v_tag_1373_; 
lean_dec(v___y_1371_);
v_tag_1373_ = 0;
struct lean_results_1 _res = {v___x_1370_, v_tag_1373_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1371_, v___y_1372_};
return _res;
}
}
else
{
uint8_t v_tag_1374_; 
v_tag_1374_ = 1;
struct lean_results_1 _res = {v___y_1365_, v_tag_1374_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue___boxed(lean_object* v_a_1375_, lean_object* v_a_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_, lean_object* v_a_1385_, lean_object* v_a_1386_, lean_object* v_a_1387_){
_start:
{
lean_object* v_res_1388_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue(v_a_1375_, v_a_1376_, v_a_1377_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_, v_a_1386_);
v_res_1388_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1388_, 0, _res.v0);
}
lean_dec(v_a_1386_);
lean_dec_ref(v_a_1385_);
lean_dec(v_a_1384_);
lean_dec_ref(v_a_1383_);
lean_dec(v_a_1382_);
lean_dec_ref(v_a_1381_);
lean_dec(v_a_1380_);
lean_dec_ref(v_a_1379_);
lean_dec(v_a_1378_);
lean_dec(v_a_1377_);
lean_dec(v_a_1376_);
lean_dec_ref(v_a_1375_);
return v_res_1388_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue_spec__0(lean_object* v_a_1389_, lean_object* v_as_1390_, lean_object* v_as_x27_1391_, lean_object* v_b_1392_, lean_object* v_a_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue_spec__0___redArg(v_a_1389_, v_as_x27_1391_, v_b_1392_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue_spec__0___boxed(lean_object** _args){
lean_object* v_a_1409_ = _args[0];
lean_object* v_as_1410_ = _args[1];
lean_object* v_as_x27_1411_ = _args[2];
lean_object* v_b_1412_ = _args[3];
lean_object* v_a_1413_ = _args[4];
lean_object* v___y_1414_ = _args[5];
lean_object* v___y_1415_ = _args[6];
lean_object* v___y_1416_ = _args[7];
lean_object* v___y_1417_ = _args[8];
lean_object* v___y_1418_ = _args[9];
lean_object* v___y_1419_ = _args[10];
lean_object* v___y_1420_ = _args[11];
lean_object* v___y_1421_ = _args[12];
lean_object* v___y_1422_ = _args[13];
lean_object* v___y_1423_ = _args[14];
lean_object* v___y_1424_ = _args[15];
lean_object* v___y_1425_ = _args[16];
lean_object* v___y_1426_ = _args[17];
_start:
{
lean_object* v_res_1427_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue_spec__0(v_a_1409_, v_as_1410_, v_as_x27_1411_, v_b_1412_, v_a_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_, v___y_1425_);
v_res_1427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1427_, 0, _res.v0);
}
lean_dec(v___y_1425_);
lean_dec_ref(v___y_1424_);
lean_dec(v___y_1423_);
lean_dec_ref(v___y_1422_);
lean_dec(v___y_1421_);
lean_dec_ref(v___y_1420_);
lean_dec(v___y_1419_);
lean_dec_ref(v___y_1418_);
lean_dec(v___y_1417_);
lean_dec(v___y_1416_);
lean_dec(v___y_1415_);
lean_dec_ref(v___y_1414_);
lean_dec(v_as_x27_1411_);
lean_dec(v_as_1410_);
lean_dec_ref(v_a_1409_);
return v_res_1427_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_go(lean_object* v_a_1428_, lean_object* v_a_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_, lean_object* v_a_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_){
_start:
{
lean_object* v___y_1441_; uint8_t v___y_1442_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectTrue(v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_, v_a_1437_, v_a_1438_, v_a_1439_);
v___y_1441_ = _res.v0;
v___y_1442_ = _res.v1;
}
if (v___y_1442_ == 0)
{
lean_object* v___y_1443_; uint8_t v___y_1444_; 
lean_dec(v___y_1441_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectFalse(v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_, v_a_1437_, v_a_1438_, v_a_1439_);
v___y_1443_ = _res.v0;
v___y_1444_ = _res.v1;
}
if (v___y_1444_ == 0)
{
lean_object* v___y_1445_; uint8_t v___y_1446_; 
lean_dec(v___y_1443_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectRelevantEqualities(v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_, v_a_1437_, v_a_1438_, v_a_1439_);
v___y_1445_ = _res.v0;
v___y_1446_ = _res.v1;
}
if (v___y_1446_ == 0)
{
lean_dec(v___y_1445_);
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_collectNumBits___redArg(v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_, v_a_1437_, v_a_1438_, v_a_1439_);
}
else
{
struct lean_results_1 _res = {v___y_1445_, v___y_1446_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1443_, v___y_1444_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1441_, v___y_1442_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_go___boxed(lean_object* v_a_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_, lean_object* v_a_1455_, lean_object* v_a_1456_, lean_object* v_a_1457_, lean_object* v_a_1458_, lean_object* v_a_1459_, lean_object* v_a_1460_, lean_object* v_a_1461_){
_start:
{
lean_object* v_res_1462_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_go(v_a_1449_, v_a_1450_, v_a_1451_, v_a_1452_, v_a_1453_, v_a_1454_, v_a_1455_, v_a_1456_, v_a_1457_, v_a_1458_, v_a_1459_, v_a_1460_);
v_res_1462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1462_, 0, _res.v0);
}
lean_dec(v_a_1460_);
lean_dec_ref(v_a_1459_);
lean_dec(v_a_1458_);
lean_dec_ref(v_a_1457_);
lean_dec(v_a_1456_);
lean_dec_ref(v_a_1455_);
lean_dec(v_a_1454_);
lean_dec_ref(v_a_1453_);
lean_dec(v_a_1452_);
lean_dec(v_a_1451_);
lean_dec(v_a_1450_);
lean_dec_ref(v_a_1449_);
return v_res_1462_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps(lean_object* v_cfg_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_, lean_object* v_a_1473_, lean_object* v_a_1474_, lean_object* v_a_1475_){
_start:
{
lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___y_1479_; uint8_t v___y_1480_; 
v___x_1477_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps___closed__0));
v___x_1478_ = lean_st_mk_ref(v___x_1477_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps_go(v_cfg_1465_, v___x_1478_, v_a_1466_, v_a_1467_, v_a_1468_, v_a_1469_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_, v_a_1475_);
v___y_1479_ = _res.v0;
v___y_1480_ = _res.v1;
}
if (v___y_1480_ == 0)
{
lean_object* v___x_1481_; uint8_t v_tag_1482_; 
lean_dec(v___y_1479_);
v___x_1481_ = lean_st_ref_get(v___x_1478_);
lean_dec(v___x_1478_);
v_tag_1482_ = 0;
struct lean_results_1 _res = {v___x_1481_, v_tag_1482_};
return _res;
}
else
{
uint8_t v_tag_1483_; 
lean_dec(v___x_1478_);
v_tag_1483_ = 1;
struct lean_results_1 _res = {v___y_1479_, v_tag_1483_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps___boxed(lean_object* v_cfg_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_){
_start:
{
lean_object* v_res_1496_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps(v_cfg_1484_, v_a_1485_, v_a_1486_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_, v_a_1493_, v_a_1494_);
v_res_1496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1496_, 0, _res.v0);
}
lean_dec(v_a_1494_);
lean_dec_ref(v_a_1493_);
lean_dec(v_a_1492_);
lean_dec_ref(v_a_1491_);
lean_dec(v_a_1490_);
lean_dec_ref(v_a_1489_);
lean_dec(v_a_1488_);
lean_dec_ref(v_a_1487_);
lean_dec(v_a_1486_);
lean_dec(v_a_1485_);
lean_dec_ref(v_cfg_1484_);
return v_res_1496_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_recordLocalHyp(lean_object* v_fvarId_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_){
_start:
{
lean_object* v___y_1505_; uint8_t v___y_1506_; 
lean_inc(v_fvarId_1497_);
{
struct lean_results_1 _res = l_Lean_FVarId_getUserName___redArg(v_fvarId_1497_, v_a_1500_, v_a_1502_, v_a_1503_);
v___y_1505_ = _res.v0;
v___y_1506_ = _res.v1;
}
if (v___y_1506_ == 0)
{
lean_object* v___y_1507_; uint8_t v___y_1508_; 
lean_inc(v_fvarId_1497_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_fvarId_1497_, v_a_1500_, v_a_1502_, v_a_1503_);
v___y_1507_ = _res.v0;
v___y_1508_ = _res.v1;
}
if (v___y_1508_ == 0)
{
lean_object* v___y_1509_; uint8_t v___y_1510_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsS(v___y_1507_, v_a_1498_, v_a_1499_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_);
v___y_1509_ = _res.v0;
v___y_1510_ = _res.v1;
}
if (v___y_1510_ == 0)
{
lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; uint8_t v_tag_1514_; 
lean_inc(v_fvarId_1497_);
v___x_1511_ = l_Lean_mkFVar(v_fvarId_1497_);
v___x_1512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1512_, 0, v_fvarId_1497_);
v___x_1513_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1513_, 0, v___y_1505_);
lean_ctor_set(v___x_1513_, 1, v___y_1509_);
lean_ctor_set(v___x_1513_, 2, v___x_1511_);
lean_ctor_set(v___x_1513_, 3, v___x_1512_);
v_tag_1514_ = 0;
struct lean_results_1 _res = {v___x_1513_, v_tag_1514_};
return _res;
}
else
{
uint8_t v_tag_1515_; 
lean_dec(v___y_1505_);
lean_dec(v_fvarId_1497_);
v_tag_1515_ = 1;
struct lean_results_1 _res = {v___y_1509_, v_tag_1515_};
return _res;
}
}
else
{
uint8_t v_tag_1516_; 
lean_dec(v___y_1505_);
lean_dec(v_fvarId_1497_);
v_tag_1516_ = 1;
struct lean_results_1 _res = {v___y_1507_, v_tag_1516_};
return _res;
}
}
else
{
uint8_t v_tag_1517_; 
lean_dec(v_fvarId_1497_);
v_tag_1517_ = 1;
struct lean_results_1 _res = {v___y_1505_, v_tag_1517_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_recordLocalHyp___boxed(lean_object* v_fvarId_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_){
_start:
{
lean_object* v_res_1526_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_recordLocalHyp(v_fvarId_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_);
v_res_1526_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1526_, 0, _res.v0);
}
lean_dec(v_a_1524_);
lean_dec_ref(v_a_1523_);
lean_dec(v_a_1522_);
lean_dec_ref(v_a_1521_);
lean_dec(v_a_1520_);
lean_dec_ref(v_a_1519_);
return v_res_1526_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1527_; 
v___x_1527_ = l_Lean_Meta_Sym_instInhabitedSymM___redArg();
return v___x_1527_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__1(lean_object* v_msg_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_){
_start:
{
lean_object* v___x_1536_; lean_object* v___x_5191__overap_1537_; lean_object* v___x_1538_; 
v___x_1536_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__1___closed__0);
v___x_5191__overap_1537_ = lean_panic_fn_borrowed(v___x_1536_, v_msg_1528_);
lean_inc(v___y_1534_);
lean_inc_ref(v___y_1533_);
lean_inc(v___y_1532_);
lean_inc_ref(v___y_1531_);
lean_inc(v___y_1530_);
lean_inc_ref(v___y_1529_);
v___x_1538_ = lean_apply_7(v___x_5191__overap_1537_, v___y_1529_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1538_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1538_);
lean_dec_ref(v___x_1538_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__1___boxed(lean_object* v_msg_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_){
_start:
{
lean_object* v_res_1547_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__1(v_msg_1539_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_, v___y_1544_, v___y_1545_);
v_res_1547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1547_, 0, _res.v0);
}
lean_dec(v___y_1545_);
lean_dec_ref(v___y_1544_);
lean_dec(v___y_1543_);
lean_dec_ref(v___y_1542_);
lean_dec(v___y_1541_);
lean_dec_ref(v___y_1540_);
return v_res_1547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2___redArg___lam__0(lean_object* v_x_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_){
_start:
{
lean_object* v___x_1556_; 
lean_inc(v___y_1550_);
lean_inc_ref(v___y_1549_);
v___x_1556_ = lean_apply_7(v_x_1548_, v___y_1549_, v___y_1550_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1556_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1556_);
lean_dec_ref(v___x_1556_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2___redArg___lam__0___boxed(lean_object* v_x_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_){
_start:
{
lean_object* v_res_1565_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2___redArg___lam__0(v_x_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_);
v_res_1565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1565_, 0, _res.v0);
}
lean_dec(v___y_1559_);
lean_dec_ref(v___y_1558_);
return v_res_1565_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2___redArg(lean_object* v_mvarId_1566_, lean_object* v_x_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_){
_start:
{
lean_object* v___f_1575_; lean_object* v___y_1576_; uint8_t v___y_1577_; 
lean_inc(v___y_1569_);
lean_inc_ref(v___y_1568_);
v___f_1575_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1575_, 0, v_x_1567_);
lean_closure_set(v___f_1575_, 1, v___y_1568_);
lean_closure_set(v___f_1575_, 2, v___y_1569_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1566_, v___f_1575_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_);
v___y_1576_ = _res.v0;
v___y_1577_ = _res.v1;
}
if (v___y_1577_ == 0)
{
struct lean_results_1 _res = {v___y_1576_, v___y_1577_};
return _res;
}
else
{
uint8_t v_tag_1578_; 
v_tag_1578_ = 1;
struct lean_results_1 _res = {v___y_1576_, v_tag_1578_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2___redArg___boxed(lean_object* v_mvarId_1579_, lean_object* v_x_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_){
_start:
{
lean_object* v_res_1588_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2___redArg(v_mvarId_1579_, v_x_1580_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_);
v_res_1588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1588_, 0, _res.v0);
}
lean_dec(v___y_1586_);
lean_dec_ref(v___y_1585_);
lean_dec(v___y_1584_);
lean_dec_ref(v___y_1583_);
lean_dec(v___y_1582_);
lean_dec_ref(v___y_1581_);
return v_res_1588_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2(lean_object* v_00_u03b1_1589_, lean_object* v_mvarId_1590_, lean_object* v_x_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2___redArg(v_mvarId_1590_, v_x_1591_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2___boxed(lean_object* v_00_u03b1_1601_, lean_object* v_mvarId_1602_, lean_object* v_x_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_){
_start:
{
lean_object* v_res_1611_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2(v_00_u03b1_1601_, v_mvarId_1602_, v_x_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_);
v_res_1611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1611_, 0, _res.v0);
}
lean_dec(v___y_1609_);
lean_dec_ref(v___y_1608_);
lean_dec(v___y_1607_);
lean_dec_ref(v___y_1606_);
lean_dec(v___y_1605_);
lean_dec_ref(v___y_1604_);
return v_res_1611_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0_spec__0(lean_object* v_msgData_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_){
_start:
{
lean_object* v___x_1618_; lean_object* v_env_1619_; uint8_t v___x_1620_; lean_object* v_env_1621_; lean_object* v___x_1622_; lean_object* v_toCold_1623_; lean_object* v_mctx_1624_; lean_object* v_lctx_1625_; lean_object* v_options_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; uint8_t v_tag_1629_; 
v___x_1618_ = lean_st_ref_get(v___y_1616_);
v_env_1619_ = lean_ctor_get(v___x_1618_, 0);
lean_inc_ref(v_env_1619_);
lean_dec(v___x_1618_);
v___x_1620_ = 0;
v_env_1621_ = l_Lean_Environment_setRecordingDeps(v_env_1619_, v___x_1620_);
v___x_1622_ = lean_st_ref_get(v___y_1614_);
v_toCold_1623_ = lean_ctor_get(v___y_1615_, 0);
v_mctx_1624_ = lean_ctor_get(v___x_1622_, 0);
lean_inc_ref(v_mctx_1624_);
lean_dec(v___x_1622_);
v_lctx_1625_ = lean_ctor_get(v___y_1613_, 2);
v_options_1626_ = lean_ctor_get(v_toCold_1623_, 2);
lean_inc_ref(v_options_1626_);
lean_inc_ref(v_lctx_1625_);
v___x_1627_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1627_, 0, v_env_1621_);
lean_ctor_set(v___x_1627_, 1, v_mctx_1624_);
lean_ctor_set(v___x_1627_, 2, v_lctx_1625_);
lean_ctor_set(v___x_1627_, 3, v_options_1626_);
v___x_1628_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1628_, 0, v___x_1627_);
lean_ctor_set(v___x_1628_, 1, v_msgData_1612_);
v_tag_1629_ = 0;
struct lean_results_1 _res = {v___x_1628_, v_tag_1629_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0_spec__0___boxed(lean_object* v_msgData_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_){
_start:
{
lean_object* v_res_1636_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0_spec__0(v_msgData_1630_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_);
v_res_1636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1636_, 0, _res.v0);
}
lean_dec(v___y_1634_);
lean_dec_ref(v___y_1633_);
lean_dec(v___y_1632_);
lean_dec_ref(v___y_1631_);
return v_res_1636_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0___redArg(lean_object* v_msg_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_){
_start:
{
lean_object* v_ref_1643_; lean_object* v___y_1644_; uint8_t v___y_1645_; lean_object* v___x_1646_; uint8_t v_tag_1647_; 
v_ref_1643_ = lean_ctor_get(v___y_1640_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0_spec__0(v_msg_1637_, v___y_1638_, v___y_1639_, v___y_1640_, v___y_1641_);
v___y_1644_ = _res.v0;
v___y_1645_ = _res.v1;
}
lean_inc(v_ref_1643_);
v___x_1646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1646_, 0, v_ref_1643_);
lean_ctor_set(v___x_1646_, 1, v___y_1644_);
v_tag_1647_ = 1;
struct lean_results_1 _res = {v___x_1646_, v_tag_1647_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0___redArg___boxed(lean_object* v_msg_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_){
_start:
{
lean_object* v_res_1654_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0___redArg(v_msg_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_);
v_res_1654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1654_, 0, _res.v0);
}
lean_dec(v___y_1652_);
lean_dec_ref(v___y_1651_);
lean_dec(v___y_1650_);
lean_dec_ref(v___y_1649_);
return v_res_1654_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1656_; lean_object* v___x_1657_; 
v___x_1656_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__0));
v___x_1657_ = l_Lean_stringToMessageData(v___x_1656_);
return v___x_1657_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__5(void){
_start:
{
lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; 
v___x_1661_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__4));
v___x_1662_ = lean_unsigned_to_nat(37u);
v___x_1663_ = lean_unsigned_to_nat(200u);
v___x_1664_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__3));
v___x_1665_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__2));
v___x_1666_ = l_mkPanicMessageWithDecl(v___x_1665_, v___x_1664_, v___x_1663_, v___x_1662_, v___x_1661_);
return v___x_1666_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0(lean_object* v_snd_1667_, lean_object* v_fst_1668_, uint8_t v___x_1669_, lean_object* v_____x_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_){
_start:
{
lean_object* v___y_1678_; uint8_t v___y_1679_; 
lean_inc(v_snd_1667_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_snd_1667_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_);
v___y_1678_ = _res.v0;
v___y_1679_ = _res.v1;
}
if (v___y_1679_ == 0)
{
lean_object* v___y_1680_; uint8_t v___y_1681_; 
lean_inc(v___y_1678_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___y_1678_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_);
v___y_1680_ = _res.v0;
v___y_1681_ = _res.v1;
}
if (v___y_1681_ == 0)
{
uint8_t v___x_1682_; 
v___x_1682_ = lean_unbox(v___y_1680_);
lean_dec(v___y_1680_);
if (v___x_1682_ == 0)
{
lean_object* v___y_1683_; uint8_t v___y_1684_; 
lean_dec(v___y_1678_);
lean_dec_ref(v_____x_1670_);
{
struct lean_results_1 _res = l_Lean_MVarId_exfalso(v_snd_1667_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_);
v___y_1683_ = _res.v0;
v___y_1684_ = _res.v1;
}
if (v___y_1684_ == 0)
{
lean_object* v___y_1685_; uint8_t v___y_1686_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessMVar(v___y_1683_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_);
v___y_1685_ = _res.v0;
v___y_1686_ = _res.v1;
}
if (v___y_1686_ == 0)
{
lean_object* v___x_1687_; uint8_t v_tag_1688_; 
v___x_1687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1687_, 0, v_fst_1668_);
lean_ctor_set(v___x_1687_, 1, v___y_1685_);
v_tag_1688_ = 0;
struct lean_results_1 _res = {v___x_1687_, v_tag_1688_};
return _res;
}
else
{
uint8_t v_tag_1689_; 
lean_dec_ref(v_fst_1668_);
v_tag_1689_ = 1;
struct lean_results_1 _res = {v___y_1685_, v_tag_1689_};
return _res;
}
}
else
{
uint8_t v_tag_1690_; 
lean_dec_ref(v_fst_1668_);
v_tag_1690_ = 1;
struct lean_results_1 _res = {v___y_1683_, v_tag_1690_};
return _res;
}
}
else
{
uint8_t v___x_1691_; 
v___x_1691_ = l_Lean_Expr_isFalse(v___y_1678_);
lean_dec(v___y_1678_);
if (v___x_1691_ == 0)
{
lean_object* v___y_1692_; uint8_t v___y_1693_; 
lean_dec_ref(v_____x_1670_);
{
struct lean_results_1 _res = l_Lean_MVarId_byContra_x3f(v_snd_1667_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_);
v___y_1692_ = _res.v0;
v___y_1693_ = _res.v1;
}
if (v___y_1693_ == 0)
{
if (lean_obj_tag(v___y_1692_) == 1)
{
lean_object* v_val_1694_; lean_object* v___y_1695_; uint8_t v___y_1696_; 
v_val_1694_ = lean_ctor_get(v___y_1692_, 0);
lean_inc(v_val_1694_);
lean_dec_ref_known(v___y_1692_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessMVar(v_val_1694_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_);
v___y_1695_ = _res.v0;
v___y_1696_ = _res.v1;
}
if (v___y_1696_ == 0)
{
lean_object* v___x_1697_; lean_object* v___y_1698_; uint8_t v___y_1699_; 
v___x_1697_ = lean_unsigned_to_nat(1u);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_introN(v___y_1695_, v___x_1697_, v___x_1669_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_);
v___y_1698_ = _res.v0;
v___y_1699_ = _res.v1;
}
if (v___y_1699_ == 0)
{
if (lean_obj_tag(v___y_1698_) == 1)
{
lean_object* v_newDecls_1700_; lean_object* v_mvarId_1701_; lean_object* v___x_1703_; uint8_t v_isShared_1704_; uint8_t v_isSharedCheck_1710_; 
v_newDecls_1700_ = lean_ctor_get(v___y_1698_, 0);
v_mvarId_1701_ = lean_ctor_get(v___y_1698_, 1);
v_isSharedCheck_1710_ = !lean_is_exclusive(v___y_1698_);
if (v_isSharedCheck_1710_ == 0)
{
v___x_1703_ = v___y_1698_;
v_isShared_1704_ = v_isSharedCheck_1710_;
goto v_resetjp_1702_;
}
else
{
lean_inc(v_mvarId_1701_);
lean_inc(v_newDecls_1700_);
lean_dec(v___y_1698_);
v___x_1703_ = lean_box(0);
v_isShared_1704_ = v_isSharedCheck_1710_;
goto v_resetjp_1702_;
}
v_resetjp_1702_:
{
lean_object* v___x_1705_; lean_object* v___x_1707_; 
v___x_1705_ = l_Array_append___redArg(v_fst_1668_, v_newDecls_1700_);
lean_dec_ref(v_newDecls_1700_);
if (v_isShared_1704_ == 0)
{
lean_ctor_set_tag(v___x_1703_, 0);
lean_ctor_set(v___x_1703_, 0, v___x_1705_);
v___x_1707_ = v___x_1703_;
goto v_reusejp_1706_;
}
else
{
lean_object* v_reuseFailAlloc_1709_; 
v_reuseFailAlloc_1709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1709_, 0, v___x_1705_);
lean_ctor_set(v_reuseFailAlloc_1709_, 1, v_mvarId_1701_);
v___x_1707_ = v_reuseFailAlloc_1709_;
goto v_reusejp_1706_;
}
v_reusejp_1706_:
{
uint8_t v_tag_1708_; 
v_tag_1708_ = 0;
struct lean_results_1 _res = {v___x_1707_, v_tag_1708_};
return _res;
}
}
}
else
{
lean_object* v___x_1711_; 
lean_dec(v___y_1698_);
lean_dec_ref(v_fst_1668_);
v___x_1711_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__1);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0___redArg(v___x_1711_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_);
}
}
else
{
uint8_t v_tag_1714_; 
lean_dec_ref(v_fst_1668_);
v_tag_1714_ = 1;
struct lean_results_1 _res = {v___y_1698_, v_tag_1714_};
return _res;
}
}
else
{
uint8_t v_tag_1715_; 
lean_dec_ref(v_fst_1668_);
v_tag_1715_ = 1;
struct lean_results_1 _res = {v___y_1695_, v_tag_1715_};
return _res;
}
}
else
{
lean_object* v___x_1716_; 
lean_dec(v___y_1692_);
lean_dec_ref(v_fst_1668_);
v___x_1716_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__5, &l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__5_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___closed__5);
return l_panic___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__1(v___x_1716_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_);
}
}
else
{
uint8_t v_tag_1719_; 
lean_dec_ref(v_fst_1668_);
v_tag_1719_ = 1;
struct lean_results_1 _res = {v___y_1692_, v_tag_1719_};
return _res;
}
}
else
{
uint8_t v_tag_1720_; 
lean_dec_ref(v_fst_1668_);
lean_dec(v_snd_1667_);
v_tag_1720_ = 0;
struct lean_results_1 _res = {v_____x_1670_, v_tag_1720_};
return _res;
}
}
}
else
{
uint8_t v_tag_1721_; 
lean_dec(v___y_1678_);
lean_dec_ref(v_____x_1670_);
lean_dec_ref(v_fst_1668_);
lean_dec(v_snd_1667_);
v_tag_1721_ = 1;
struct lean_results_1 _res = {v___y_1680_, v_tag_1721_};
return _res;
}
}
else
{
uint8_t v_tag_1722_; 
lean_dec_ref(v_____x_1670_);
lean_dec_ref(v_fst_1668_);
lean_dec(v_snd_1667_);
v_tag_1722_ = 1;
struct lean_results_1 _res = {v___y_1678_, v_tag_1722_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___boxed(lean_object* v_snd_1723_, lean_object* v_fst_1724_, lean_object* v___x_1725_, lean_object* v_____x_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_){
_start:
{
uint8_t v___x_6616__boxed_1734_; lean_object* v_res_1735_; 
v___x_6616__boxed_1734_ = lean_unbox(v___x_1725_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0(v_snd_1723_, v_fst_1724_, v___x_6616__boxed_1734_, v_____x_1726_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_);
v_res_1735_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1735_, 0, _res.v0);
}
lean_dec(v___y_1732_);
lean_dec_ref(v___y_1731_);
lean_dec(v___y_1730_);
lean_dec_ref(v___y_1729_);
lean_dec(v___y_1728_);
lean_dec_ref(v___y_1727_);
return v_res_1735_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction(lean_object* v_goal_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_){
_start:
{
lean_object* v___x_1746_; uint8_t v___x_1747_; lean_object* v_____x_1749_; lean_object* v_fst_1750_; lean_object* v_snd_1751_; lean_object* v___y_1752_; lean_object* v___y_1753_; lean_object* v___y_1754_; lean_object* v___y_1755_; lean_object* v___y_1756_; lean_object* v___y_1757_; lean_object* v___y_1762_; uint8_t v___y_1763_; 
v___x_1746_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___closed__0));
v___x_1747_ = 1;
lean_inc(v_goal_1738_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_intros(v_goal_1738_, v___x_1746_, v___x_1747_, v_a_1739_, v_a_1740_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_);
v___y_1762_ = _res.v0;
v___y_1763_ = _res.v1;
}
if (v___y_1763_ == 0)
{
if (!lean_is_scalar(v___y_1762_))
{
lean_object* v_newDecls_1765_; lean_object* v_mvarId_1766_; lean_object* v___x_1768_; uint8_t v_isShared_1769_; uint8_t v_isSharedCheck_1773_; 
lean_dec(v_goal_1738_);
v_newDecls_1765_ = lean_ctor_get(v___y_1762_, 0);
v_mvarId_1766_ = lean_ctor_get(v___y_1762_, 1);
v_isSharedCheck_1773_ = !lean_is_exclusive(v___y_1762_);
if (v_isSharedCheck_1773_ == 0)
{
v___x_1768_ = v___y_1762_;
v_isShared_1769_ = v_isSharedCheck_1773_;
goto v_resetjp_1767_;
}
else
{
lean_inc(v_mvarId_1766_);
lean_inc(v_newDecls_1765_);
lean_dec(v___y_1762_);
v___x_1768_ = lean_box(0);
v_isShared_1769_ = v_isSharedCheck_1773_;
goto v_resetjp_1767_;
}
v_resetjp_1767_:
{
lean_object* v___x_1771_; 
lean_inc(v_mvarId_1766_);
lean_inc_ref(v_newDecls_1765_);
if (v_isShared_1769_ == 0)
{
lean_ctor_set_tag(v___x_1768_, 0);
v___x_1771_ = v___x_1768_;
goto v_reusejp_1770_;
}
else
{
lean_object* v_reuseFailAlloc_1772_; 
v_reuseFailAlloc_1772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1772_, 0, v_newDecls_1765_);
lean_ctor_set(v_reuseFailAlloc_1772_, 1, v_mvarId_1766_);
v___x_1771_ = v_reuseFailAlloc_1772_;
goto v_reusejp_1770_;
}
v_reusejp_1770_:
{
v_____x_1749_ = v___x_1771_;
v_fst_1750_ = v_newDecls_1765_;
v_snd_1751_ = v_mvarId_1766_;
v___y_1752_ = v_a_1739_;
v___y_1753_ = v_a_1740_;
v___y_1754_ = v_a_1741_;
v___y_1755_ = v_a_1742_;
v___y_1756_ = v_a_1743_;
v___y_1757_ = v_a_1744_;
goto v___jp_1748_;
}
}
}
else
{
lean_object* v___x_1764_; 
lean_inc(v_goal_1738_);
v___x_1764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1764_, 0, v___x_1746_);
lean_ctor_set(v___x_1764_, 1, v_goal_1738_);
v_____x_1749_ = v___x_1764_;
v_fst_1750_ = v___x_1746_;
v_snd_1751_ = v_goal_1738_;
v___y_1752_ = v_a_1739_;
v___y_1753_ = v_a_1740_;
v___y_1754_ = v_a_1741_;
v___y_1755_ = v_a_1742_;
v___y_1756_ = v_a_1743_;
v___y_1757_ = v_a_1744_;
goto v___jp_1748_;
}
}
else
{
uint8_t v_tag_1774_; 
lean_dec(v_goal_1738_);
v_tag_1774_ = 1;
struct lean_results_1 _res = {v___y_1762_, v_tag_1774_};
return _res;
}
v___jp_1748_:
{
lean_object* v___x_1758_; lean_object* v___f_1759_; 
v___x_1758_ = lean_box(v___x_1747_);
lean_inc(v_snd_1751_);
v___f_1759_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___lam__0___boxed), 11, 4);
lean_closure_set(v___f_1759_, 0, v_snd_1751_);
lean_closure_set(v___f_1759_, 1, v_fst_1750_);
lean_closure_set(v___f_1759_, 2, v___x_1758_);
lean_closure_set(v___f_1759_, 3, v_____x_1749_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2___redArg(v_snd_1751_, v___f_1759_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___boxed(lean_object* v_goal_1775_, lean_object* v_a_1776_, lean_object* v_a_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_, lean_object* v_a_1780_, lean_object* v_a_1781_, lean_object* v_a_1782_){
_start:
{
lean_object* v_res_1783_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction(v_goal_1775_, v_a_1776_, v_a_1777_, v_a_1778_, v_a_1779_, v_a_1780_, v_a_1781_);
v_res_1783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1783_, 0, _res.v0);
}
lean_dec(v_a_1781_);
lean_dec_ref(v_a_1780_);
lean_dec(v_a_1779_);
lean_dec_ref(v_a_1778_);
lean_dec(v_a_1777_);
lean_dec_ref(v_a_1776_);
return v_res_1783_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0(lean_object* v_00_u03b1_1784_, lean_object* v_msg_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0___redArg(v_msg_1785_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0___boxed(lean_object* v_00_u03b1_1795_, lean_object* v_msg_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_){
_start:
{
lean_object* v_res_1804_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0(v_00_u03b1_1795_, v_msg_1796_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_);
v_res_1804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1804_, 0, _res.v0);
}
lean_dec(v___y_1802_);
lean_dec_ref(v___y_1801_);
lean_dec(v___y_1800_);
lean_dec_ref(v___y_1799_);
lean_dec(v___y_1798_);
lean_dec_ref(v___y_1797_);
return v_res_1804_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupGrindTarget___redArg(lean_object* v_goal_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_, lean_object* v_a_1811_){
_start:
{
lean_object* v_toGoalState_1813_; lean_object* v_mvarId_1814_; lean_object* v___x_1816_; uint8_t v_isShared_1817_; uint8_t v_isSharedCheck_1834_; 
v_toGoalState_1813_ = lean_ctor_get(v_goal_1805_, 0);
v_mvarId_1814_ = lean_ctor_get(v_goal_1805_, 1);
v_isSharedCheck_1834_ = !lean_is_exclusive(v_goal_1805_);
if (v_isSharedCheck_1834_ == 0)
{
v___x_1816_ = v_goal_1805_;
v_isShared_1817_ = v_isSharedCheck_1834_;
goto v_resetjp_1815_;
}
else
{
lean_inc(v_mvarId_1814_);
lean_inc(v_toGoalState_1813_);
lean_dec(v_goal_1805_);
v___x_1816_ = lean_box(0);
v_isShared_1817_ = v_isSharedCheck_1834_;
goto v_resetjp_1815_;
}
v_resetjp_1815_:
{
lean_object* v___y_1818_; uint8_t v___y_1819_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction(v_mvarId_1814_, v_a_1806_, v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
v___y_1818_ = _res.v0;
v___y_1819_ = _res.v1;
}
if (v___y_1819_ == 0)
{
lean_object* v_fst_1820_; lean_object* v_snd_1821_; lean_object* v___x_1823_; uint8_t v_isShared_1824_; uint8_t v_isSharedCheck_1832_; 
v_fst_1820_ = lean_ctor_get(v___y_1818_, 0);
v_snd_1821_ = lean_ctor_get(v___y_1818_, 1);
v_isSharedCheck_1832_ = !lean_is_exclusive(v___y_1818_);
if (v_isSharedCheck_1832_ == 0)
{
v___x_1823_ = v___y_1818_;
v_isShared_1824_ = v_isSharedCheck_1832_;
goto v_resetjp_1822_;
}
else
{
lean_inc(v_snd_1821_);
lean_inc(v_fst_1820_);
lean_dec(v___y_1818_);
v___x_1823_ = lean_box(0);
v_isShared_1824_ = v_isSharedCheck_1832_;
goto v_resetjp_1822_;
}
v_resetjp_1822_:
{
lean_object* v___x_1826_; 
if (v_isShared_1817_ == 0)
{
lean_ctor_set(v___x_1816_, 1, v_snd_1821_);
v___x_1826_ = v___x_1816_;
goto v_reusejp_1825_;
}
else
{
lean_object* v_reuseFailAlloc_1831_; 
v_reuseFailAlloc_1831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1831_, 0, v_toGoalState_1813_);
lean_ctor_set(v_reuseFailAlloc_1831_, 1, v_snd_1821_);
v___x_1826_ = v_reuseFailAlloc_1831_;
goto v_reusejp_1825_;
}
v_reusejp_1825_:
{
lean_object* v___x_1828_; 
if (v_isShared_1824_ == 0)
{
lean_ctor_set(v___x_1823_, 1, v___x_1826_);
v___x_1828_ = v___x_1823_;
goto v_reusejp_1827_;
}
else
{
lean_object* v_reuseFailAlloc_1830_; 
v_reuseFailAlloc_1830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1830_, 0, v_fst_1820_);
lean_ctor_set(v_reuseFailAlloc_1830_, 1, v___x_1826_);
v___x_1828_ = v_reuseFailAlloc_1830_;
goto v_reusejp_1827_;
}
v_reusejp_1827_:
{
uint8_t v_tag_1829_; 
v_tag_1829_ = 0;
struct lean_results_1 _res = {v___x_1828_, v_tag_1829_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1833_; 
lean_del_object(v___x_1816_);
lean_dec_ref(v_toGoalState_1813_);
v_tag_1833_ = 1;
struct lean_results_1 _res = {v___y_1818_, v_tag_1833_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupGrindTarget___redArg___boxed(lean_object* v_goal_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_){
_start:
{
lean_object* v_res_1843_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupGrindTarget___redArg(v_goal_1835_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_, v_a_1841_);
v_res_1843_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1843_, 0, _res.v0);
}
lean_dec(v_a_1841_);
lean_dec_ref(v_a_1840_);
lean_dec(v_a_1839_);
lean_dec_ref(v_a_1838_);
lean_dec(v_a_1837_);
lean_dec_ref(v_a_1836_);
return v_res_1843_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupGrindTarget(lean_object* v_goal_1844_, lean_object* v_a_1845_, lean_object* v_a_1846_, lean_object* v_a_1847_, lean_object* v_a_1848_, lean_object* v_a_1849_, lean_object* v_a_1850_, lean_object* v_a_1851_, lean_object* v_a_1852_, lean_object* v_a_1853_){
_start:
{
return l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupGrindTarget___redArg(v_goal_1844_, v_a_1848_, v_a_1849_, v_a_1850_, v_a_1851_, v_a_1852_, v_a_1853_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupGrindTarget___boxed(lean_object* v_goal_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_, lean_object* v_a_1863_, lean_object* v_a_1864_, lean_object* v_a_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_){
_start:
{
lean_object* v_res_1868_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupGrindTarget(v_goal_1857_, v_a_1858_, v_a_1859_, v_a_1860_, v_a_1861_, v_a_1862_, v_a_1863_, v_a_1864_, v_a_1865_, v_a_1866_);
v_res_1868_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1868_, 0, _res.v0);
}
lean_dec(v_a_1866_);
lean_dec_ref(v_a_1865_);
lean_dec(v_a_1864_);
lean_dec_ref(v_a_1863_);
lean_dec(v_a_1862_);
lean_dec_ref(v_a_1861_);
lean_dec(v_a_1860_);
lean_dec_ref(v_a_1859_);
lean_dec(v_a_1858_);
return v_res_1868_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps_spec__0(size_t v_sz_1869_, size_t v_i_1870_, lean_object* v_bs_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_){
_start:
{
uint8_t v___x_1879_; 
v___x_1879_ = lean_usize_dec_lt(v_i_1870_, v_sz_1869_);
if (v___x_1879_ == 0)
{
uint8_t v_tag_1880_; 
v_tag_1880_ = 0;
struct lean_results_1 _res = {v_bs_1871_, v_tag_1880_};
return _res;
}
else
{
lean_object* v_v_1881_; lean_object* v___x_1882_; lean_object* v_bs_x27_1883_; lean_object* v___y_1884_; uint8_t v___y_1885_; 
v_v_1881_ = lean_array_uget(v_bs_1871_, v_i_1870_);
v___x_1882_ = lean_unsigned_to_nat(0u);
v_bs_x27_1883_ = lean_array_uset(v_bs_1871_, v_i_1870_, v___x_1882_);
lean_inc(v_v_1881_);
{
struct lean_results_1 _res = l_Lean_FVarId_getUserName___redArg(v_v_1881_, v___y_1874_, v___y_1876_, v___y_1877_);
v___y_1884_ = _res.v0;
v___y_1885_ = _res.v1;
}
if (v___y_1885_ == 0)
{
lean_object* v___y_1886_; uint8_t v___y_1887_; 
lean_inc(v_v_1881_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_v_1881_, v___y_1874_, v___y_1876_, v___y_1877_);
v___y_1886_ = _res.v0;
v___y_1887_ = _res.v1;
}
if (v___y_1887_ == 0)
{
lean_object* v___y_1888_; uint8_t v___y_1889_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateMVarsS(v___y_1886_, v___y_1872_, v___y_1873_, v___y_1874_, v___y_1875_, v___y_1876_, v___y_1877_);
v___y_1888_ = _res.v0;
v___y_1889_ = _res.v1;
}
if (v___y_1889_ == 0)
{
lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; size_t v___x_1893_; size_t v___x_1894_; lean_object* v___x_1895_; 
lean_inc(v_v_1881_);
v___x_1890_ = l_Lean_mkFVar(v_v_1881_);
v___x_1891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1891_, 0, v_v_1881_);
v___x_1892_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1892_, 0, v___y_1884_);
lean_ctor_set(v___x_1892_, 1, v___y_1888_);
lean_ctor_set(v___x_1892_, 2, v___x_1890_);
lean_ctor_set(v___x_1892_, 3, v___x_1891_);
v___x_1893_ = ((size_t)1ULL);
v___x_1894_ = lean_usize_add(v_i_1870_, v___x_1893_);
v___x_1895_ = lean_array_uset(v_bs_x27_1883_, v_i_1870_, v___x_1892_);
v_i_1870_ = v___x_1894_;
v_bs_1871_ = v___x_1895_;
goto _start;
}
else
{
uint8_t v_tag_1898_; 
lean_dec(v___y_1884_);
lean_dec_ref(v_bs_x27_1883_);
lean_dec(v_v_1881_);
v_tag_1898_ = 1;
struct lean_results_1 _res = {v___y_1888_, v_tag_1898_};
return _res;
}
}
else
{
uint8_t v_tag_1899_; 
lean_dec(v___y_1884_);
lean_dec_ref(v_bs_x27_1883_);
lean_dec(v_v_1881_);
v_tag_1899_ = 1;
struct lean_results_1 _res = {v___y_1886_, v_tag_1899_};
return _res;
}
}
else
{
uint8_t v_tag_1900_; 
lean_dec_ref(v_bs_x27_1883_);
lean_dec(v_v_1881_);
v_tag_1900_ = 1;
struct lean_results_1 _res = {v___y_1884_, v_tag_1900_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps_spec__0___boxed(lean_object* v_sz_1901_, lean_object* v_i_1902_, lean_object* v_bs_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_){
_start:
{
size_t v_sz_boxed_1911_; size_t v_i_boxed_1912_; lean_object* v_res_1913_; 
v_sz_boxed_1911_ = lean_unbox_usize(v_sz_1901_);
lean_dec(v_sz_1901_);
v_i_boxed_1912_ = lean_unbox_usize(v_i_1902_);
lean_dec(v_i_1902_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps_spec__0(v_sz_boxed_1911_, v_i_boxed_1912_, v_bs_1903_, v___y_1904_, v___y_1905_, v___y_1906_, v___y_1907_, v___y_1908_, v___y_1909_);
v_res_1913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1913_, 0, _res.v0);
}
lean_dec(v___y_1909_);
lean_dec_ref(v___y_1908_);
lean_dec(v___y_1907_);
lean_dec_ref(v___y_1906_);
lean_dec(v___y_1905_);
lean_dec_ref(v___y_1904_);
return v_res_1913_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps___lam__0(lean_object* v_snd_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_){
_start:
{
lean_object* v___y_1922_; uint8_t v___y_1923_; 
{
struct lean_results_1 _res = l_Lean_Meta_getPropHyps(v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_);
v___y_1922_ = _res.v0;
v___y_1923_ = _res.v1;
}
if (v___y_1923_ == 0)
{
size_t v_sz_1924_; size_t v___x_1925_; lean_object* v___y_1926_; uint8_t v___y_1927_; 
v_sz_1924_ = lean_array_size(v___y_1922_);
v___x_1925_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps_spec__0(v_sz_1924_, v___x_1925_, v___y_1922_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_);
v___y_1926_ = _res.v0;
v___y_1927_ = _res.v1;
}
if (v___y_1927_ == 0)
{
lean_object* v___x_1928_; uint8_t v_tag_1929_; 
v___x_1928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1928_, 0, v___y_1926_);
lean_ctor_set(v___x_1928_, 1, v_snd_1914_);
v_tag_1929_ = 0;
struct lean_results_1 _res = {v___x_1928_, v_tag_1929_};
return _res;
}
else
{
uint8_t v_tag_1930_; 
lean_dec(v_snd_1914_);
v_tag_1930_ = 1;
struct lean_results_1 _res = {v___y_1926_, v_tag_1930_};
return _res;
}
}
else
{
uint8_t v_tag_1931_; 
lean_dec(v_snd_1914_);
v_tag_1931_ = 1;
struct lean_results_1 _res = {v___y_1922_, v_tag_1931_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps___lam__0___boxed(lean_object* v_snd_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_, lean_object* v___y_1935_, lean_object* v___y_1936_, lean_object* v___y_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_){
_start:
{
lean_object* v_res_1940_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps___lam__0(v_snd_1932_, v___y_1933_, v___y_1934_, v___y_1935_, v___y_1936_, v___y_1937_, v___y_1938_);
v_res_1940_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1940_, 0, _res.v0);
}
lean_dec(v___y_1938_);
lean_dec_ref(v___y_1937_);
lean_dec(v___y_1936_);
lean_dec_ref(v___y_1935_);
lean_dec(v___y_1934_);
lean_dec_ref(v___y_1933_);
return v_res_1940_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps(lean_object* v_g_1941_, lean_object* v_a_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_){
_start:
{
lean_object* v___y_1949_; uint8_t v___y_1950_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessMVar(v_g_1941_, v_a_1942_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_, v_a_1947_);
v___y_1949_ = _res.v0;
v___y_1950_ = _res.v1;
}
if (v___y_1950_ == 0)
{
lean_object* v___y_1951_; uint8_t v___y_1952_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction(v___y_1949_, v_a_1942_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_, v_a_1947_);
v___y_1951_ = _res.v0;
v___y_1952_ = _res.v1;
}
if (v___y_1952_ == 0)
{
lean_object* v_snd_1953_; lean_object* v___f_1954_; 
v_snd_1953_ = lean_ctor_get(v___y_1951_, 1);
lean_inc_n(v_snd_1953_, 2);
lean_dec(v___y_1951_);
v___f_1954_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1954_, 0, v_snd_1953_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__2___redArg(v_snd_1953_, v___f_1954_, v_a_1942_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_, v_a_1947_);
}
else
{
uint8_t v_tag_1957_; 
v_tag_1957_ = 1;
struct lean_results_1 _res = {v___y_1951_, v_tag_1957_};
return _res;
}
}
else
{
uint8_t v_tag_1958_; 
v_tag_1958_ = 1;
struct lean_results_1 _res = {v___y_1949_, v_tag_1958_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps___boxed(lean_object* v_g_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_){
_start:
{
lean_object* v_res_1967_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps(v_g_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v_a_1965_);
v_res_1967_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1967_, 0, _res.v0);
}
lean_dec(v_a_1965_);
lean_dec_ref(v_a_1964_);
lean_dec(v_a_1963_);
lean_dec_ref(v_a_1962_);
lean_dec(v_a_1961_);
lean_dec_ref(v_a_1960_);
return v_res_1967_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1___redArg___lam__0(lean_object* v_x_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_, lean_object* v___y_1977_){
_start:
{
lean_object* v___x_1979_; 
lean_inc(v___y_1973_);
lean_inc_ref(v___y_1972_);
lean_inc(v___y_1971_);
lean_inc_ref(v___y_1970_);
lean_inc(v___y_1969_);
v___x_1979_ = lean_apply_10(v_x_1968_, v___y_1969_, v___y_1970_, v___y_1971_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_, v___y_1976_, v___y_1977_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1979_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1979_);
lean_dec_ref(v___x_1979_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1___redArg___lam__0___boxed(lean_object* v_x_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_){
_start:
{
lean_object* v_res_1991_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1___redArg___lam__0(v_x_1980_, v___y_1981_, v___y_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_, v___y_1988_, v___y_1989_);
v_res_1991_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1991_, 0, _res.v0);
}
lean_dec(v___y_1985_);
lean_dec_ref(v___y_1984_);
lean_dec(v___y_1983_);
lean_dec_ref(v___y_1982_);
lean_dec(v___y_1981_);
return v_res_1991_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1___redArg(lean_object* v_mvarId_1992_, lean_object* v_x_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_){
_start:
{
lean_object* v___f_2004_; lean_object* v___y_2005_; uint8_t v___y_2006_; 
lean_inc(v___y_1998_);
lean_inc_ref(v___y_1997_);
lean_inc(v___y_1996_);
lean_inc_ref(v___y_1995_);
lean_inc(v___y_1994_);
v___f_2004_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_2004_, 0, v_x_1993_);
lean_closure_set(v___f_2004_, 1, v___y_1994_);
lean_closure_set(v___f_2004_, 2, v___y_1995_);
lean_closure_set(v___f_2004_, 3, v___y_1996_);
lean_closure_set(v___f_2004_, 4, v___y_1997_);
lean_closure_set(v___f_2004_, 5, v___y_1998_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1992_, v___f_2004_, v___y_1999_, v___y_2000_, v___y_2001_, v___y_2002_);
v___y_2005_ = _res.v0;
v___y_2006_ = _res.v1;
}
if (v___y_2006_ == 0)
{
struct lean_results_1 _res = {v___y_2005_, v___y_2006_};
return _res;
}
else
{
uint8_t v_tag_2007_; 
v_tag_2007_ = 1;
struct lean_results_1 _res = {v___y_2005_, v_tag_2007_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1___redArg___boxed(lean_object* v_mvarId_2008_, lean_object* v_x_2009_, lean_object* v___y_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_){
_start:
{
lean_object* v_res_2020_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1___redArg(v_mvarId_2008_, v_x_2009_, v___y_2010_, v___y_2011_, v___y_2012_, v___y_2013_, v___y_2014_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_);
v_res_2020_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2020_, 0, _res.v0);
}
lean_dec(v___y_2018_);
lean_dec_ref(v___y_2017_);
lean_dec(v___y_2016_);
lean_dec_ref(v___y_2015_);
lean_dec(v___y_2014_);
lean_dec_ref(v___y_2013_);
lean_dec(v___y_2012_);
lean_dec_ref(v___y_2011_);
lean_dec(v___y_2010_);
return v_res_2020_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1(lean_object* v_00_u03b1_2021_, lean_object* v_mvarId_2022_, lean_object* v_x_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1___redArg(v_mvarId_2022_, v_x_2023_, v___y_2024_, v___y_2025_, v___y_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1___boxed(lean_object* v_00_u03b1_2036_, lean_object* v_mvarId_2037_, lean_object* v_x_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_){
_start:
{
lean_object* v_res_2049_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1(v_00_u03b1_2036_, v_mvarId_2037_, v_x_2038_, v___y_2039_, v___y_2040_, v___y_2041_, v___y_2042_, v___y_2043_, v___y_2044_, v___y_2045_, v___y_2046_, v___y_2047_);
v_res_2049_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2049_, 0, _res.v0);
}
lean_dec(v___y_2047_);
lean_dec_ref(v___y_2046_);
lean_dec(v___y_2045_);
lean_dec_ref(v___y_2044_);
lean_dec(v___y_2043_);
lean_dec_ref(v___y_2042_);
lean_dec(v___y_2041_);
lean_dec_ref(v___y_2040_);
lean_dec(v___y_2039_);
return v_res_2049_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0_spec__0___redArg(lean_object* v_as_2050_, size_t v_i_2051_, size_t v_stop_2052_, lean_object* v_b_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_, lean_object* v___y_2059_, lean_object* v___y_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_){
_start:
{
lean_object* v_a_2065_; uint8_t v___x_2070_; 
v___x_2070_ = lean_usize_dec_eq(v_i_2051_, v_stop_2052_);
if (v___x_2070_ == 0)
{
lean_object* v___x_2071_; lean_object* v___y_2072_; uint8_t v___y_2073_; 
v___x_2071_ = lean_array_uget_borrowed(v_as_2050_, v_i_2051_);
lean_inc(v___x_2071_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v___x_2071_, v___y_2059_, v___y_2061_, v___y_2062_);
v___y_2072_ = _res.v0;
v___y_2073_ = _res.v1;
}
if (v___y_2073_ == 0)
{
lean_object* v___y_2074_; uint8_t v___y_2075_; 
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___y_2072_, v___y_2059_, v___y_2060_, v___y_2061_, v___y_2062_);
v___y_2074_ = _res.v0;
v___y_2075_ = _res.v1;
}
if (v___y_2075_ == 0)
{
uint8_t v___x_2076_; 
v___x_2076_ = lean_unbox(v___y_2074_);
lean_dec(v___y_2074_);
if (v___x_2076_ == 0)
{
v_a_2065_ = v_b_2053_;
goto v___jp_2064_;
}
else
{
lean_object* v___y_2077_; uint8_t v___y_2078_; 
lean_inc(v___x_2071_);
{
struct lean_results_1 _res = l_Lean_FVarId_getUserName___redArg(v___x_2071_, v___y_2059_, v___y_2061_, v___y_2062_);
v___y_2077_ = _res.v0;
v___y_2078_ = _res.v1;
}
if (v___y_2078_ == 0)
{
lean_object* v___y_2079_; uint8_t v___y_2080_; 
lean_inc(v___x_2071_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v___x_2071_, v___y_2059_, v___y_2061_, v___y_2062_);
v___y_2079_ = _res.v0;
v___y_2080_ = _res.v1;
}
if (v___y_2080_ == 0)
{
lean_object* v___y_2081_; uint8_t v___y_2082_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_preprocessLight___redArg(v___y_2079_, v___y_2054_, v___y_2055_, v___y_2056_, v___y_2057_, v___y_2058_, v___y_2059_, v___y_2060_, v___y_2061_, v___y_2062_);
v___y_2081_ = _res.v0;
v___y_2082_ = _res.v1;
}
if (v___y_2082_ == 0)
{
lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; 
lean_inc_n(v___x_2071_, 2);
v___x_2083_ = l_Lean_mkFVar(v___x_2071_);
v___x_2084_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2084_, 0, v___x_2071_);
v___x_2085_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2085_, 0, v___y_2077_);
lean_ctor_set(v___x_2085_, 1, v___y_2081_);
lean_ctor_set(v___x_2085_, 2, v___x_2083_);
lean_ctor_set(v___x_2085_, 3, v___x_2084_);
v___x_2086_ = lean_array_push(v_b_2053_, v___x_2085_);
v_a_2065_ = v___x_2086_;
goto v___jp_2064_;
}
else
{
uint8_t v_tag_2087_; 
lean_dec(v___y_2077_);
lean_dec_ref(v_b_2053_);
v_tag_2087_ = 1;
struct lean_results_1 _res = {v___y_2081_, v_tag_2087_};
return _res;
}
}
else
{
uint8_t v_tag_2088_; 
lean_dec(v___y_2077_);
lean_dec_ref(v_b_2053_);
v_tag_2088_ = 1;
struct lean_results_1 _res = {v___y_2079_, v_tag_2088_};
return _res;
}
}
else
{
uint8_t v_tag_2089_; 
lean_dec_ref(v_b_2053_);
v_tag_2089_ = 1;
struct lean_results_1 _res = {v___y_2077_, v_tag_2089_};
return _res;
}
}
}
else
{
uint8_t v_tag_2090_; 
lean_dec_ref(v_b_2053_);
v_tag_2090_ = 1;
struct lean_results_1 _res = {v___y_2074_, v_tag_2090_};
return _res;
}
}
else
{
uint8_t v_tag_2091_; 
lean_dec_ref(v_b_2053_);
v_tag_2091_ = 1;
struct lean_results_1 _res = {v___y_2072_, v_tag_2091_};
return _res;
}
}
else
{
uint8_t v_tag_2092_; 
v_tag_2092_ = 0;
struct lean_results_1 _res = {v_b_2053_, v_tag_2092_};
return _res;
}
v___jp_2064_:
{
size_t v___x_2066_; size_t v___x_2067_; 
v___x_2066_ = ((size_t)1ULL);
v___x_2067_ = lean_usize_add(v_i_2051_, v___x_2066_);
v_i_2051_ = v___x_2067_;
v_b_2053_ = v_a_2065_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0_spec__0___redArg___boxed(lean_object* v_as_2093_, lean_object* v_i_2094_, lean_object* v_stop_2095_, lean_object* v_b_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_){
_start:
{
size_t v_i_boxed_2107_; size_t v_stop_boxed_2108_; lean_object* v_res_2109_; 
v_i_boxed_2107_ = lean_unbox_usize(v_i_2094_);
lean_dec(v_i_2094_);
v_stop_boxed_2108_ = lean_unbox_usize(v_stop_2095_);
lean_dec(v_stop_2095_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0_spec__0___redArg(v_as_2093_, v_i_boxed_2107_, v_stop_boxed_2108_, v_b_2096_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_, v___y_2105_);
v_res_2109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2109_, 0, _res.v0);
}
lean_dec(v___y_2105_);
lean_dec_ref(v___y_2104_);
lean_dec(v___y_2103_);
lean_dec_ref(v___y_2102_);
lean_dec(v___y_2101_);
lean_dec_ref(v___y_2100_);
lean_dec(v___y_2099_);
lean_dec_ref(v___y_2098_);
lean_dec(v___y_2097_);
lean_dec_ref(v_as_2093_);
return v_res_2109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0(lean_object* v_as_2110_, lean_object* v_start_2111_, lean_object* v_stop_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_){
_start:
{
lean_object* v___x_2124_; uint8_t v___x_2125_; 
v___x_2124_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps___closed__0));
v___x_2125_ = lean_nat_dec_lt(v_start_2111_, v_stop_2112_);
if (v___x_2125_ == 0)
{
uint8_t v_tag_2126_; 
v_tag_2126_ = 0;
struct lean_results_1 _res = {v___x_2124_, v_tag_2126_};
return _res;
}
else
{
lean_object* v___x_2127_; uint8_t v___x_2128_; 
v___x_2127_ = lean_array_get_size(v_as_2110_);
v___x_2128_ = lean_nat_dec_le(v_stop_2112_, v___x_2127_);
if (v___x_2128_ == 0)
{
uint8_t v___x_2129_; 
v___x_2129_ = lean_nat_dec_lt(v_start_2111_, v___x_2127_);
if (v___x_2129_ == 0)
{
uint8_t v_tag_2130_; 
v_tag_2130_ = 0;
struct lean_results_1 _res = {v___x_2124_, v_tag_2130_};
return _res;
}
else
{
size_t v___x_2131_; size_t v___x_2132_; 
v___x_2131_ = lean_usize_of_nat(v_start_2111_);
v___x_2132_ = lean_usize_of_nat(v___x_2127_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0_spec__0___redArg(v_as_2110_, v___x_2131_, v___x_2132_, v___x_2124_, v___y_2114_, v___y_2115_, v___y_2116_, v___y_2117_, v___y_2118_, v___y_2119_, v___y_2120_, v___y_2121_, v___y_2122_);
}
}
else
{
size_t v___x_2135_; size_t v___x_2136_; 
v___x_2135_ = lean_usize_of_nat(v_start_2111_);
v___x_2136_ = lean_usize_of_nat(v_stop_2112_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0_spec__0___redArg(v_as_2110_, v___x_2135_, v___x_2136_, v___x_2124_, v___y_2114_, v___y_2115_, v___y_2116_, v___y_2117_, v___y_2118_, v___y_2119_, v___y_2120_, v___y_2121_, v___y_2122_);
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0___boxed(lean_object* v_as_2139_, lean_object* v_start_2140_, lean_object* v_stop_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_){
_start:
{
lean_object* v_res_2153_; 
{
struct lean_results_1 _res = l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0(v_as_2139_, v_start_2140_, v_stop_2141_, v___y_2142_, v___y_2143_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_);
v_res_2153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2153_, 0, _res.v0);
}
lean_dec(v___y_2151_);
lean_dec_ref(v___y_2150_);
lean_dec(v___y_2149_);
lean_dec_ref(v___y_2148_);
lean_dec(v___y_2147_);
lean_dec_ref(v___y_2146_);
lean_dec(v___y_2145_);
lean_dec_ref(v___y_2144_);
lean_dec(v___y_2143_);
lean_dec(v___y_2142_);
lean_dec(v_stop_2141_);
lean_dec(v_start_2140_);
lean_dec_ref(v_as_2139_);
return v_res_2153_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget___lam__0(lean_object* v_snd_2154_, lean_object* v_config_2155_, lean_object* v_fst_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_){
_start:
{
lean_object* v___x_2167_; lean_object* v___y_2168_; uint8_t v___y_2169_; 
v___x_2167_ = lean_st_mk_ref(v_snd_2154_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_collectGoalHyps(v_config_2155_, v___x_2167_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v___y_2168_ = _res.v0;
v___y_2169_ = _res.v1;
}
if (v___y_2169_ == 0)
{
lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___y_2172_; uint8_t v___y_2173_; 
v___x_2170_ = lean_unsigned_to_nat(0u);
v___x_2171_ = lean_array_get_size(v_fst_2156_);
{
struct lean_results_1 _res = l_Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0(v_fst_2156_, v___x_2170_, v___x_2171_, v___x_2167_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v___y_2172_ = _res.v0;
v___y_2173_ = _res.v1;
}
if (v___y_2173_ == 0)
{
lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; uint8_t v_tag_2177_; 
v___x_2174_ = l_Array_append___redArg(v___y_2168_, v___y_2172_);
lean_dec(v___y_2172_);
v___x_2175_ = lean_st_ref_get(v___x_2167_);
lean_dec(v___x_2167_);
v___x_2176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2176_, 0, v___x_2174_);
lean_ctor_set(v___x_2176_, 1, v___x_2175_);
v_tag_2177_ = 0;
struct lean_results_1 _res = {v___x_2176_, v_tag_2177_};
return _res;
}
else
{
uint8_t v_tag_2178_; 
lean_dec(v___y_2168_);
lean_dec(v___x_2167_);
v_tag_2178_ = 1;
struct lean_results_1 _res = {v___y_2172_, v_tag_2178_};
return _res;
}
}
else
{
uint8_t v_tag_2179_; 
lean_dec(v___x_2167_);
v_tag_2179_ = 1;
struct lean_results_1 _res = {v___y_2168_, v_tag_2179_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget___lam__0___boxed(lean_object* v_snd_2180_, lean_object* v_config_2181_, lean_object* v_fst_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_){
_start:
{
lean_object* v_res_2193_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget___lam__0(v_snd_2180_, v_config_2181_, v_fst_2182_, v___y_2183_, v___y_2184_, v___y_2185_, v___y_2186_, v___y_2187_, v___y_2188_, v___y_2189_, v___y_2190_, v___y_2191_);
v_res_2193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2193_, 0, _res.v0);
}
lean_dec(v___y_2191_);
lean_dec_ref(v___y_2190_);
lean_dec(v___y_2189_);
lean_dec_ref(v___y_2188_);
lean_dec(v___y_2187_);
lean_dec_ref(v___y_2186_);
lean_dec(v___y_2185_);
lean_dec_ref(v___y_2184_);
lean_dec(v___y_2183_);
lean_dec_ref(v_fst_2182_);
lean_dec_ref(v_config_2181_);
return v_res_2193_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget(lean_object* v_a_2194_, lean_object* v_a_2195_, lean_object* v_a_2196_, lean_object* v_a_2197_, lean_object* v_a_2198_, lean_object* v_a_2199_, lean_object* v_a_2200_, lean_object* v_a_2201_, lean_object* v_a_2202_, lean_object* v_a_2203_, lean_object* v_a_2204_){
_start:
{
lean_object* v_fst_2207_; lean_object* v_snd_2208_; lean_object* v___y_2209_; lean_object* v___y_2210_; lean_object* v___y_2211_; lean_object* v___y_2212_; lean_object* v___y_2213_; lean_object* v___y_2214_; lean_object* v___y_2215_; lean_object* v___y_2216_; lean_object* v___y_2217_; lean_object* v___y_2218_; lean_object* v___y_2219_; lean_object* v___x_2250_; lean_object* v_target_2251_; 
v___x_2250_ = lean_st_ref_get(v_a_2195_);
v_target_2251_ = lean_ctor_get(v___x_2250_, 2);
lean_inc_ref(v_target_2251_);
lean_dec(v___x_2250_);
switch(lean_ptr_tag(v_target_2251_))
{
case 0:
{
lean_object* v_hyps_2252_; lean_object* v___x_2253_; uint8_t v_tag_2254_; 
v_hyps_2252_ = lean_ctor_get(v_target_2251_, 1);
lean_inc_ref(v_hyps_2252_);
lean_dec_ref_known(v_target_2251_, 2);
v___x_2253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2253_, 0, v_hyps_2252_);
v_tag_2254_ = 0;
struct lean_results_1 _res = {v___x_2253_, v_tag_2254_};
return _res;
}
case 1:
{
lean_object* v_mvar_2255_; lean_object* v___x_2257_; uint8_t v_isShared_2258_; uint8_t v_isSharedCheck_2284_; 
v_mvar_2255_ = lean_ctor_get(v_target_2251_, 0);
v_isSharedCheck_2284_ = !lean_is_exclusive(v_target_2251_);
if (v_isSharedCheck_2284_ == 0)
{
v___x_2257_ = v_target_2251_;
v_isShared_2258_ = v_isSharedCheck_2284_;
goto v_resetjp_2256_;
}
else
{
lean_inc(v_mvar_2255_);
lean_dec(v_target_2251_);
v___x_2257_ = lean_box(0);
v_isShared_2258_ = v_isSharedCheck_2284_;
goto v_resetjp_2256_;
}
v_resetjp_2256_:
{
lean_object* v___y_2259_; uint8_t v___y_2260_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_collectMVarHyps(v_mvar_2255_, v_a_2199_, v_a_2200_, v_a_2201_, v_a_2202_, v_a_2203_, v_a_2204_);
v___y_2259_ = _res.v0;
v___y_2260_ = _res.v1;
}
if (v___y_2260_ == 0)
{
lean_object* v_fst_2261_; lean_object* v_snd_2262_; lean_object* v___x_2264_; 
v_fst_2261_ = lean_ctor_get(v___y_2259_, 0);
lean_inc(v_fst_2261_);
v_snd_2262_ = lean_ctor_get(v___y_2259_, 1);
lean_inc(v_snd_2262_);
lean_dec(v___y_2259_);
if (v_isShared_2258_ == 0)
{
lean_ctor_set(v___x_2257_, 0, v_snd_2262_);
v___x_2264_ = v___x_2257_;
goto v_reusejp_2263_;
}
else
{
lean_object* v_reuseFailAlloc_2282_; 
v_reuseFailAlloc_2282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2282_, 0, v_snd_2262_);
v___x_2264_ = v_reuseFailAlloc_2282_;
goto v_reusejp_2263_;
}
v_reusejp_2263_:
{
lean_object* v___x_2265_; lean_object* v_caches_2266_; lean_object* v_typeAnalysis_2267_; lean_object* v_hypotheses_2268_; uint8_t v_didChange_2269_; lean_object* v_eprBvProblem_2270_; lean_object* v___x_2272_; uint8_t v_isShared_2273_; uint8_t v_isSharedCheck_2280_; 
v___x_2265_ = lean_st_ref_take(v_a_2195_);
v_caches_2266_ = lean_ctor_get(v___x_2265_, 0);
v_typeAnalysis_2267_ = lean_ctor_get(v___x_2265_, 1);
v_hypotheses_2268_ = lean_ctor_get(v___x_2265_, 3);
v_didChange_2269_ = lean_ctor_get_uint8(v___x_2265_, sizeof(void*)*5);
v_eprBvProblem_2270_ = lean_ctor_get(v___x_2265_, 4);
v_isSharedCheck_2280_ = !lean_is_exclusive(v___x_2265_);
if (v_isSharedCheck_2280_ == 0)
{
lean_object* v_unused_2281_; 
v_unused_2281_ = lean_ctor_get(v___x_2265_, 2);
lean_dec(v_unused_2281_);
v___x_2272_ = v___x_2265_;
v_isShared_2273_ = v_isSharedCheck_2280_;
goto v_resetjp_2271_;
}
else
{
lean_inc(v_eprBvProblem_2270_);
lean_inc(v_hypotheses_2268_);
lean_inc(v_typeAnalysis_2267_);
lean_inc(v_caches_2266_);
lean_dec(v___x_2265_);
v___x_2272_ = lean_box(0);
v_isShared_2273_ = v_isSharedCheck_2280_;
goto v_resetjp_2271_;
}
v_resetjp_2271_:
{
lean_object* v___x_2275_; 
if (v_isShared_2273_ == 0)
{
lean_ctor_set(v___x_2272_, 2, v___x_2264_);
v___x_2275_ = v___x_2272_;
goto v_reusejp_2274_;
}
else
{
lean_object* v_reuseFailAlloc_2279_; 
v_reuseFailAlloc_2279_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2279_, 0, v_caches_2266_);
lean_ctor_set(v_reuseFailAlloc_2279_, 1, v_typeAnalysis_2267_);
lean_ctor_set(v_reuseFailAlloc_2279_, 2, v___x_2264_);
lean_ctor_set(v_reuseFailAlloc_2279_, 3, v_hypotheses_2268_);
lean_ctor_set(v_reuseFailAlloc_2279_, 4, v_eprBvProblem_2270_);
lean_ctor_set_uint8(v_reuseFailAlloc_2279_, sizeof(void*)*5, v_didChange_2269_);
v___x_2275_ = v_reuseFailAlloc_2279_;
goto v_reusejp_2274_;
}
v_reusejp_2274_:
{
lean_object* v___x_2276_; lean_object* v___x_2277_; uint8_t v_tag_2278_; 
v___x_2276_ = lean_st_ref_put(v_a_2195_, v___x_2275_);
v___x_2277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2277_, 0, v_fst_2261_);
v_tag_2278_ = 0;
struct lean_results_1 _res = {v___x_2277_, v_tag_2278_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2283_; 
lean_del_object(v___x_2257_);
v_tag_2283_ = 1;
struct lean_results_1 _res = {v___y_2259_, v_tag_2283_};
return _res;
}
}
}
case 2:
{
lean_object* v_goal_2285_; lean_object* v_mode_2286_; uint8_t v___x_2287_; 
v_goal_2285_ = lean_ctor_get(v_target_2251_, 0);
lean_inc_ref(v_goal_2285_);
lean_dec_ref_known(v_target_2251_, 1);
v_mode_2286_ = lean_ctor_get(v_a_2194_, 1);
v___x_2287_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Mode_isPush(v_mode_2286_);
if (v___x_2287_ == 0)
{
lean_object* v___y_2288_; uint8_t v___y_2289_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupGrindTarget___redArg(v_goal_2285_, v_a_2199_, v_a_2200_, v_a_2201_, v_a_2202_, v_a_2203_, v_a_2204_);
v___y_2288_ = _res.v0;
v___y_2289_ = _res.v1;
}
if (v___y_2289_ == 0)
{
lean_object* v_fst_2290_; lean_object* v_snd_2291_; 
v_fst_2290_ = lean_ctor_get(v___y_2288_, 0);
lean_inc(v_fst_2290_);
v_snd_2291_ = lean_ctor_get(v___y_2288_, 1);
lean_inc(v_snd_2291_);
lean_dec(v___y_2288_);
v_fst_2207_ = v_fst_2290_;
v_snd_2208_ = v_snd_2291_;
v___y_2209_ = v_a_2194_;
v___y_2210_ = v_a_2195_;
v___y_2211_ = v_a_2196_;
v___y_2212_ = v_a_2197_;
v___y_2213_ = v_a_2198_;
v___y_2214_ = v_a_2199_;
v___y_2215_ = v_a_2200_;
v___y_2216_ = v_a_2201_;
v___y_2217_ = v_a_2202_;
v___y_2218_ = v_a_2203_;
v___y_2219_ = v_a_2204_;
goto v___jp_2206_;
}
else
{
uint8_t v_tag_2292_; 
v_tag_2292_ = 1;
struct lean_results_1 _res = {v___y_2288_, v_tag_2292_};
return _res;
}
}
else
{
lean_object* v___x_2293_; 
v___x_2293_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction___closed__0));
v_fst_2207_ = v___x_2293_;
v_snd_2208_ = v_goal_2285_;
v___y_2209_ = v_a_2194_;
v___y_2210_ = v_a_2195_;
v___y_2211_ = v_a_2196_;
v___y_2212_ = v_a_2197_;
v___y_2213_ = v_a_2198_;
v___y_2214_ = v_a_2199_;
v___y_2215_ = v_a_2200_;
v___y_2216_ = v_a_2201_;
v___y_2217_ = v_a_2202_;
v___y_2218_ = v_a_2203_;
v___y_2219_ = v_a_2204_;
goto v___jp_2206_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_2206_:
{
lean_object* v_toGoalState_2220_; uint8_t v_inconsistent_2221_; 
v_toGoalState_2220_ = lean_ctor_get(v_snd_2208_, 0);
v_inconsistent_2221_ = lean_ctor_get_uint8(v_toGoalState_2220_, sizeof(void*)*22 + 8);
if (v_inconsistent_2221_ == 0)
{
lean_object* v_mvarId_2222_; lean_object* v_config_2223_; lean_object* v___f_2224_; lean_object* v___y_2225_; uint8_t v___y_2226_; 
v_mvarId_2222_ = lean_ctor_get(v_snd_2208_, 1);
lean_inc(v_mvarId_2222_);
v_config_2223_ = lean_ctor_get(v___y_2209_, 0);
lean_inc_ref(v_config_2223_);
v___f_2224_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget___lam__0___boxed), 13, 3);
lean_closure_set(v___f_2224_, 0, v_snd_2208_);
lean_closure_set(v___f_2224_, 1, v_config_2223_);
lean_closure_set(v___f_2224_, 2, v_fst_2207_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__1___redArg(v_mvarId_2222_, v___f_2224_, v___y_2211_, v___y_2212_, v___y_2213_, v___y_2214_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_);
v___y_2225_ = _res.v0;
v___y_2226_ = _res.v1;
}
if (v___y_2226_ == 0)
{
lean_object* v_fst_2227_; lean_object* v_snd_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v_caches_2231_; lean_object* v_typeAnalysis_2232_; lean_object* v_hypotheses_2233_; uint8_t v_didChange_2234_; lean_object* v_eprBvProblem_2235_; lean_object* v___x_2237_; uint8_t v_isShared_2238_; uint8_t v_isSharedCheck_2245_; 
v_fst_2227_ = lean_ctor_get(v___y_2225_, 0);
lean_inc(v_fst_2227_);
v_snd_2228_ = lean_ctor_get(v___y_2225_, 1);
lean_inc(v_snd_2228_);
lean_dec(v___y_2225_);
v___x_2229_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2229_, 0, v_snd_2228_);
v___x_2230_ = lean_st_ref_take(v___y_2210_);
v_caches_2231_ = lean_ctor_get(v___x_2230_, 0);
v_typeAnalysis_2232_ = lean_ctor_get(v___x_2230_, 1);
v_hypotheses_2233_ = lean_ctor_get(v___x_2230_, 3);
v_didChange_2234_ = lean_ctor_get_uint8(v___x_2230_, sizeof(void*)*5);
v_eprBvProblem_2235_ = lean_ctor_get(v___x_2230_, 4);
v_isSharedCheck_2245_ = !lean_is_exclusive(v___x_2230_);
if (v_isSharedCheck_2245_ == 0)
{
lean_object* v_unused_2246_; 
v_unused_2246_ = lean_ctor_get(v___x_2230_, 2);
lean_dec(v_unused_2246_);
v___x_2237_ = v___x_2230_;
v_isShared_2238_ = v_isSharedCheck_2245_;
goto v_resetjp_2236_;
}
else
{
lean_inc(v_eprBvProblem_2235_);
lean_inc(v_hypotheses_2233_);
lean_inc(v_typeAnalysis_2232_);
lean_inc(v_caches_2231_);
lean_dec(v___x_2230_);
v___x_2237_ = lean_box(0);
v_isShared_2238_ = v_isSharedCheck_2245_;
goto v_resetjp_2236_;
}
v_resetjp_2236_:
{
lean_object* v___x_2240_; 
if (v_isShared_2238_ == 0)
{
lean_ctor_set(v___x_2237_, 2, v___x_2229_);
v___x_2240_ = v___x_2237_;
goto v_reusejp_2239_;
}
else
{
lean_object* v_reuseFailAlloc_2244_; 
v_reuseFailAlloc_2244_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2244_, 0, v_caches_2231_);
lean_ctor_set(v_reuseFailAlloc_2244_, 1, v_typeAnalysis_2232_);
lean_ctor_set(v_reuseFailAlloc_2244_, 2, v___x_2229_);
lean_ctor_set(v_reuseFailAlloc_2244_, 3, v_hypotheses_2233_);
lean_ctor_set(v_reuseFailAlloc_2244_, 4, v_eprBvProblem_2235_);
lean_ctor_set_uint8(v_reuseFailAlloc_2244_, sizeof(void*)*5, v_didChange_2234_);
v___x_2240_ = v_reuseFailAlloc_2244_;
goto v_reusejp_2239_;
}
v_reusejp_2239_:
{
lean_object* v___x_2241_; lean_object* v___x_2242_; uint8_t v_tag_2243_; 
v___x_2241_ = lean_st_ref_put(v___y_2210_, v___x_2240_);
v___x_2242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2242_, 0, v_fst_2227_);
v_tag_2243_ = 0;
struct lean_results_1 _res = {v___x_2242_, v_tag_2243_};
return _res;
}
}
}
else
{
uint8_t v_tag_2247_; 
v_tag_2247_ = 1;
struct lean_results_1 _res = {v___y_2225_, v_tag_2247_};
return _res;
}
}
else
{
lean_object* v___x_2248_; uint8_t v_tag_2249_; 
lean_dec_ref(v_snd_2208_);
lean_dec_ref(v_fst_2207_);
v___x_2248_ = lean_box(0);
v_tag_2249_ = 0;
struct lean_results_1 _res = {v___x_2248_, v_tag_2249_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget___boxed(lean_object* v_a_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_, lean_object* v_a_2298_, lean_object* v_a_2299_, lean_object* v_a_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_){
_start:
{
lean_object* v_res_2306_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget(v_a_2294_, v_a_2295_, v_a_2296_, v_a_2297_, v_a_2298_, v_a_2299_, v_a_2300_, v_a_2301_, v_a_2302_, v_a_2303_, v_a_2304_);
v_res_2306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2306_, 0, _res.v0);
}
lean_dec(v_a_2304_);
lean_dec_ref(v_a_2303_);
lean_dec(v_a_2302_);
lean_dec_ref(v_a_2301_);
lean_dec(v_a_2300_);
lean_dec_ref(v_a_2299_);
lean_dec(v_a_2298_);
lean_dec_ref(v_a_2297_);
lean_dec(v_a_2296_);
lean_dec(v_a_2295_);
lean_dec_ref(v_a_2294_);
return v_res_2306_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0_spec__0(lean_object* v_as_2307_, size_t v_i_2308_, size_t v_stop_2309_, lean_object* v_b_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0_spec__0___redArg(v_as_2307_, v_i_2308_, v_stop_2309_, v_b_2310_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_, v___y_2318_, v___y_2319_, v___y_2320_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0_spec__0___boxed(lean_object* v_as_2324_, lean_object* v_i_2325_, lean_object* v_stop_2326_, lean_object* v_b_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_){
_start:
{
size_t v_i_boxed_2339_; size_t v_stop_boxed_2340_; lean_object* v_res_2341_; 
v_i_boxed_2339_ = lean_unbox_usize(v_i_2325_);
lean_dec(v_i_2325_);
v_stop_boxed_2340_ = lean_unbox_usize(v_stop_2326_);
lean_dec(v_stop_2326_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget_spec__0_spec__0(v_as_2324_, v_i_boxed_2339_, v_stop_boxed_2340_, v_b_2327_, v___y_2328_, v___y_2329_, v___y_2330_, v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_);
v_res_2341_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2341_, 0, _res.v0);
}
lean_dec(v___y_2337_);
lean_dec_ref(v___y_2336_);
lean_dec(v___y_2335_);
lean_dec_ref(v___y_2334_);
lean_dec(v___y_2333_);
lean_dec_ref(v___y_2332_);
lean_dec(v___y_2331_);
lean_dec_ref(v___y_2330_);
lean_dec(v___y_2329_);
lean_dec(v___y_2328_);
lean_dec_ref(v_as_2324_);
return v_res_2341_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; 
v___x_2342_ = lean_unsigned_to_nat(32u);
v___x_2343_ = lean_mk_empty_array_with_capacity(v___x_2342_);
v___x_2344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2344_, 0, v___x_2343_);
return v___x_2344_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg___closed__1(void){
_start:
{
size_t v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; 
v___x_2345_ = ((size_t)5ULL);
v___x_2346_ = lean_unsigned_to_nat(0u);
v___x_2347_ = lean_unsigned_to_nat(32u);
v___x_2348_ = lean_mk_empty_array_with_capacity(v___x_2347_);
v___x_2349_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg___closed__0);
v___x_2350_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2350_, 0, v___x_2349_);
lean_ctor_set(v___x_2350_, 1, v___x_2348_);
lean_ctor_set(v___x_2350_, 2, v___x_2346_);
lean_ctor_set(v___x_2350_, 3, v___x_2346_);
lean_ctor_set_usize(v___x_2350_, 4, v___x_2345_);
return v___x_2350_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg(lean_object* v___y_2351_){
_start:
{
lean_object* v___x_2353_; lean_object* v_traceState_2354_; lean_object* v_traces_2355_; lean_object* v___x_2356_; lean_object* v_traceState_2357_; lean_object* v_env_2358_; lean_object* v_nextMacroScope_2359_; lean_object* v_ngen_2360_; lean_object* v_auxDeclNGen_2361_; lean_object* v_cache_2362_; lean_object* v_recordedDeps_2363_; lean_object* v_messages_2364_; lean_object* v_infoState_2365_; lean_object* v_snapshotTasks_2366_; lean_object* v___x_2368_; uint8_t v_isShared_2369_; uint8_t v_isSharedCheck_2385_; 
v___x_2353_ = lean_st_ref_get(v___y_2351_);
v_traceState_2354_ = lean_ctor_get(v___x_2353_, 4);
lean_inc_ref(v_traceState_2354_);
lean_dec(v___x_2353_);
v_traces_2355_ = lean_ctor_get(v_traceState_2354_, 0);
lean_inc_ref(v_traces_2355_);
lean_dec_ref(v_traceState_2354_);
v___x_2356_ = lean_st_ref_take(v___y_2351_);
v_traceState_2357_ = lean_ctor_get(v___x_2356_, 4);
v_env_2358_ = lean_ctor_get(v___x_2356_, 0);
v_nextMacroScope_2359_ = lean_ctor_get(v___x_2356_, 1);
v_ngen_2360_ = lean_ctor_get(v___x_2356_, 2);
v_auxDeclNGen_2361_ = lean_ctor_get(v___x_2356_, 3);
v_cache_2362_ = lean_ctor_get(v___x_2356_, 5);
v_recordedDeps_2363_ = lean_ctor_get(v___x_2356_, 6);
v_messages_2364_ = lean_ctor_get(v___x_2356_, 7);
v_infoState_2365_ = lean_ctor_get(v___x_2356_, 8);
v_snapshotTasks_2366_ = lean_ctor_get(v___x_2356_, 9);
v_isSharedCheck_2385_ = !lean_is_exclusive(v___x_2356_);
if (v_isSharedCheck_2385_ == 0)
{
v___x_2368_ = v___x_2356_;
v_isShared_2369_ = v_isSharedCheck_2385_;
goto v_resetjp_2367_;
}
else
{
lean_inc(v_snapshotTasks_2366_);
lean_inc(v_infoState_2365_);
lean_inc(v_messages_2364_);
lean_inc(v_recordedDeps_2363_);
lean_inc(v_cache_2362_);
lean_inc(v_traceState_2357_);
lean_inc(v_auxDeclNGen_2361_);
lean_inc(v_ngen_2360_);
lean_inc(v_nextMacroScope_2359_);
lean_inc(v_env_2358_);
lean_dec(v___x_2356_);
v___x_2368_ = lean_box(0);
v_isShared_2369_ = v_isSharedCheck_2385_;
goto v_resetjp_2367_;
}
v_resetjp_2367_:
{
uint64_t v_tid_2370_; lean_object* v___x_2372_; uint8_t v_isShared_2373_; uint8_t v_isSharedCheck_2383_; 
v_tid_2370_ = lean_ctor_get_uint64(v_traceState_2357_, sizeof(void*)*1);
v_isSharedCheck_2383_ = !lean_is_exclusive(v_traceState_2357_);
if (v_isSharedCheck_2383_ == 0)
{
lean_object* v_unused_2384_; 
v_unused_2384_ = lean_ctor_get(v_traceState_2357_, 0);
lean_dec(v_unused_2384_);
v___x_2372_ = v_traceState_2357_;
v_isShared_2373_ = v_isSharedCheck_2383_;
goto v_resetjp_2371_;
}
else
{
lean_dec(v_traceState_2357_);
v___x_2372_ = lean_box(0);
v_isShared_2373_ = v_isSharedCheck_2383_;
goto v_resetjp_2371_;
}
v_resetjp_2371_:
{
lean_object* v___x_2374_; lean_object* v___x_2376_; 
v___x_2374_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg___closed__1);
if (v_isShared_2373_ == 0)
{
lean_ctor_set(v___x_2372_, 0, v___x_2374_);
v___x_2376_ = v___x_2372_;
goto v_reusejp_2375_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v___x_2374_);
lean_ctor_set_uint64(v_reuseFailAlloc_2382_, sizeof(void*)*1, v_tid_2370_);
v___x_2376_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2375_;
}
v_reusejp_2375_:
{
lean_object* v___x_2378_; 
if (v_isShared_2369_ == 0)
{
lean_ctor_set(v___x_2368_, 4, v___x_2376_);
v___x_2378_ = v___x_2368_;
goto v_reusejp_2377_;
}
else
{
lean_object* v_reuseFailAlloc_2381_; 
v_reuseFailAlloc_2381_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2381_, 0, v_env_2358_);
lean_ctor_set(v_reuseFailAlloc_2381_, 1, v_nextMacroScope_2359_);
lean_ctor_set(v_reuseFailAlloc_2381_, 2, v_ngen_2360_);
lean_ctor_set(v_reuseFailAlloc_2381_, 3, v_auxDeclNGen_2361_);
lean_ctor_set(v_reuseFailAlloc_2381_, 4, v___x_2376_);
lean_ctor_set(v_reuseFailAlloc_2381_, 5, v_cache_2362_);
lean_ctor_set(v_reuseFailAlloc_2381_, 6, v_recordedDeps_2363_);
lean_ctor_set(v_reuseFailAlloc_2381_, 7, v_messages_2364_);
lean_ctor_set(v_reuseFailAlloc_2381_, 8, v_infoState_2365_);
lean_ctor_set(v_reuseFailAlloc_2381_, 9, v_snapshotTasks_2366_);
v___x_2378_ = v_reuseFailAlloc_2381_;
goto v_reusejp_2377_;
}
v_reusejp_2377_:
{
lean_object* v___x_2379_; uint8_t v_tag_2380_; 
v___x_2379_ = lean_st_ref_put(v___y_2351_, v___x_2378_);
v_tag_2380_ = 0;
struct lean_results_1 _res = {v_traces_2355_, v_tag_2380_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg___boxed(lean_object* v___y_2386_, lean_object* v___y_2387_){
_start:
{
lean_object* v_res_2388_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg(v___y_2386_);
v_res_2388_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2388_, 0, _res.v0);
}
lean_dec(v___y_2386_);
return v_res_2388_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2(lean_object* v___y_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_, lean_object* v___y_2397_, lean_object* v___y_2398_, lean_object* v___y_2399_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg(v___y_2399_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___boxed(lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_, lean_object* v___y_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_){
_start:
{
lean_object* v_res_2415_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2(v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_, v___y_2410_, v___y_2411_, v___y_2412_, v___y_2413_);
v_res_2415_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2415_, 0, _res.v0);
}
lean_dec(v___y_2413_);
lean_dec_ref(v___y_2412_);
lean_dec(v___y_2411_);
lean_dec_ref(v___y_2410_);
lean_dec(v___y_2409_);
lean_dec_ref(v___y_2408_);
lean_dec(v___y_2407_);
lean_dec_ref(v___y_2406_);
lean_dec(v___y_2405_);
lean_dec(v___y_2404_);
lean_dec_ref(v___y_2403_);
return v_res_2415_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__3(lean_object* v_opts_2416_, lean_object* v_opt_2417_){
_start:
{
lean_object* v_name_2418_; lean_object* v_defValue_2419_; lean_object* v_map_2420_; lean_object* v___x_2421_; 
v_name_2418_ = lean_ctor_get(v_opt_2417_, 0);
v_defValue_2419_ = lean_ctor_get(v_opt_2417_, 1);
v_map_2420_ = lean_ctor_get(v_opts_2416_, 0);
v___x_2421_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2420_, v_name_2418_);
if (!lean_is_scalar(v___x_2421_))
{
lean_object* v_val_2423_; 
v_val_2423_ = lean_ctor_get(v___x_2421_, 0);
lean_inc(v_val_2423_);
lean_dec_ref_known(v___x_2421_, 1);
if (lean_obj_tag(v_val_2423_) == 1)
{
uint8_t v_v_2424_; 
v_v_2424_ = lean_ctor_get_uint8(v_val_2423_, 0);
lean_dec_ref_known(v_val_2423_, 0);
return v_v_2424_;
}
else
{
uint8_t v___x_2425_; 
lean_dec(v_val_2423_);
v___x_2425_ = lean_unbox(v_defValue_2419_);
return v___x_2425_;
}
}
else
{
uint8_t v___x_2422_; 
v___x_2422_ = lean_unbox(v_defValue_2419_);
return v___x_2422_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__3___boxed(lean_object* v_opts_2426_, lean_object* v_opt_2427_){
_start:
{
uint8_t v_res_2428_; lean_object* v_r_2429_; 
v_res_2428_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__3(v_opts_2426_, v_opt_2427_);
lean_dec_ref(v_opt_2427_);
lean_dec_ref(v_opts_2426_);
v_r_2429_ = lean_box(v_res_2428_);
return v_r_2429_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2431_; lean_object* v___x_2432_; 
v___x_2431_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___lam__0___closed__0));
v___x_2432_ = l_Lean_stringToMessageData(v___x_2431_);
return v___x_2432_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___lam__0(lean_object* v_x_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_, lean_object* v___y_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_, lean_object* v___y_2439_, lean_object* v___y_2440_, lean_object* v___y_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_){
_start:
{
lean_object* v___x_2446_; uint8_t v_tag_2447_; 
v___x_2446_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___lam__0___closed__1, &l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___lam__0___closed__1);
v_tag_2447_ = 0;
struct lean_results_1 _res = {v___x_2446_, v_tag_2447_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___lam__0___boxed(lean_object* v_x_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_){
_start:
{
lean_object* v_res_2461_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___lam__0(v_x_2448_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_, v___y_2454_, v___y_2455_, v___y_2456_, v___y_2457_, v___y_2458_, v___y_2459_);
v_res_2461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2461_, 0, _res.v0);
}
lean_dec(v___y_2459_);
lean_dec_ref(v___y_2458_);
lean_dec(v___y_2457_);
lean_dec_ref(v___y_2456_);
lean_dec(v___y_2455_);
lean_dec_ref(v___y_2454_);
lean_dec(v___y_2453_);
lean_dec_ref(v___y_2452_);
lean_dec(v___y_2451_);
lean_dec(v___y_2450_);
lean_dec_ref(v___y_2449_);
lean_dec_ref(v_x_2448_);
return v_res_2461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__8(lean_object* v_opts_2462_, lean_object* v_opt_2463_){
_start:
{
lean_object* v_name_2464_; lean_object* v_defValue_2465_; lean_object* v_map_2466_; lean_object* v___x_2467_; 
v_name_2464_ = lean_ctor_get(v_opt_2463_, 0);
v_defValue_2465_ = lean_ctor_get(v_opt_2463_, 1);
v_map_2466_ = lean_ctor_get(v_opts_2462_, 0);
v___x_2467_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2466_, v_name_2464_);
if (!lean_is_scalar(v___x_2467_))
{
lean_object* v_val_2468_; 
v_val_2468_ = lean_ctor_get(v___x_2467_, 0);
lean_inc(v_val_2468_);
lean_dec_ref_known(v___x_2467_, 1);
if (lean_obj_tag(v_val_2468_) == 3)
{
lean_object* v_v_2469_; 
v_v_2469_ = lean_ctor_get(v_val_2468_, 0);
lean_inc(v_v_2469_);
lean_dec_ref_known(v_val_2468_, 1);
return v_v_2469_;
}
else
{
lean_dec(v_val_2468_);
lean_inc(v_defValue_2465_);
return v_defValue_2465_;
}
}
else
{
lean_inc(v_defValue_2465_);
return v_defValue_2465_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__8___boxed(lean_object* v_opts_2470_, lean_object* v_opt_2471_){
_start:
{
lean_object* v_res_2472_; 
v_res_2472_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__8(v_opts_2470_, v_opt_2471_);
lean_dec_ref(v_opt_2471_);
lean_dec_ref(v_opts_2470_);
return v_res_2472_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__7(lean_object* v_e_2473_){
_start:
{
if (lean_ptr_tag(v_e_2473_) == 0)
{
uint8_t v___x_2474_; 
v___x_2474_ = 2;
return v___x_2474_;
}
else
{
uint8_t v___x_2475_; 
v___x_2475_ = 0;
return v___x_2475_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__7___boxed(lean_object* v_e_2476_){
_start:
{
uint8_t v_res_2477_; lean_object* v_r_2478_; 
v_res_2477_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__7(v_e_2476_);
lean_dec_ref(v_e_2476_);
v_r_2478_ = lean_box(v_res_2477_);
return v_r_2478_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5_spec__6(size_t v_sz_2479_, size_t v_i_2480_, lean_object* v_bs_2481_){
_start:
{
uint8_t v___x_2482_; 
v___x_2482_ = lean_usize_dec_lt(v_i_2480_, v_sz_2479_);
if (v___x_2482_ == 0)
{
return v_bs_2481_;
}
else
{
lean_object* v_v_2483_; lean_object* v_msg_2484_; lean_object* v___x_2485_; lean_object* v_bs_x27_2486_; size_t v___x_2487_; size_t v___x_2488_; lean_object* v___x_2489_; 
v_v_2483_ = lean_array_uget_borrowed(v_bs_2481_, v_i_2480_);
v_msg_2484_ = lean_ctor_get(v_v_2483_, 1);
lean_inc_ref(v_msg_2484_);
v___x_2485_ = lean_unsigned_to_nat(0u);
v_bs_x27_2486_ = lean_array_uset(v_bs_2481_, v_i_2480_, v___x_2485_);
v___x_2487_ = ((size_t)1ULL);
v___x_2488_ = lean_usize_add(v_i_2480_, v___x_2487_);
v___x_2489_ = lean_array_uset(v_bs_x27_2486_, v_i_2480_, v_msg_2484_);
v_i_2480_ = v___x_2488_;
v_bs_2481_ = v___x_2489_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5_spec__6___boxed(lean_object* v_sz_2491_, lean_object* v_i_2492_, lean_object* v_bs_2493_){
_start:
{
size_t v_sz_boxed_2494_; size_t v_i_boxed_2495_; lean_object* v_res_2496_; 
v_sz_boxed_2494_ = lean_unbox_usize(v_sz_2491_);
lean_dec(v_sz_2491_);
v_i_boxed_2495_ = lean_unbox_usize(v_i_2492_);
lean_dec(v_i_2492_);
v_res_2496_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5_spec__6(v_sz_boxed_2494_, v_i_boxed_2495_, v_bs_2493_);
return v_res_2496_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5___redArg(lean_object* v_oldTraces_2497_, lean_object* v_data_2498_, lean_object* v_ref_2499_, lean_object* v_msg_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_){
_start:
{
lean_object* v_toCold_2506_; lean_object* v_currRecDepth_2507_; lean_object* v_ref_2508_; uint16_t v_optionFlags_2509_; uint8_t v_suppressElabErrors_2510_; uint8_t v_checkDeprecated_2511_; uint8_t v_isRecordingDeps_2512_; lean_object* v_ref_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v_traceState_2516_; lean_object* v_traces_2517_; lean_object* v___x_2518_; size_t v_sz_2519_; size_t v___x_2520_; lean_object* v___x_2521_; lean_object* v_msg_2522_; lean_object* v___y_2523_; uint8_t v___y_2524_; lean_object* v___x_2525_; lean_object* v_traceState_2526_; lean_object* v_env_2527_; lean_object* v_nextMacroScope_2528_; lean_object* v_ngen_2529_; lean_object* v_auxDeclNGen_2530_; lean_object* v_cache_2531_; lean_object* v_recordedDeps_2532_; lean_object* v_messages_2533_; lean_object* v_infoState_2534_; lean_object* v_snapshotTasks_2535_; lean_object* v___x_2537_; uint8_t v_isShared_2538_; uint8_t v_isSharedCheck_2556_; 
v_toCold_2506_ = lean_ctor_get(v___y_2503_, 0);
v_currRecDepth_2507_ = lean_ctor_get(v___y_2503_, 1);
v_ref_2508_ = lean_ctor_get(v___y_2503_, 2);
v_optionFlags_2509_ = lean_ctor_get_uint16(v___y_2503_, sizeof(void*)*3);
v_suppressElabErrors_2510_ = lean_ctor_get_uint8(v___y_2503_, sizeof(void*)*3 + 2);
v_checkDeprecated_2511_ = lean_ctor_get_uint8(v___y_2503_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2512_ = lean_ctor_get_uint8(v___y_2503_, sizeof(void*)*3 + 4);
v_ref_2513_ = l_Lean_replaceRef(v_ref_2499_, v_ref_2508_);
lean_inc(v_currRecDepth_2507_);
lean_inc_ref(v_toCold_2506_);
v___x_2514_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2514_, 0, v_toCold_2506_);
lean_ctor_set(v___x_2514_, 1, v_currRecDepth_2507_);
lean_ctor_set(v___x_2514_, 2, v_ref_2513_);
lean_ctor_set_uint16(v___x_2514_, sizeof(void*)*3, v_optionFlags_2509_);
lean_ctor_set_uint8(v___x_2514_, sizeof(void*)*3 + 2, v_suppressElabErrors_2510_);
lean_ctor_set_uint8(v___x_2514_, sizeof(void*)*3 + 3, v_checkDeprecated_2511_);
lean_ctor_set_uint8(v___x_2514_, sizeof(void*)*3 + 4, v_isRecordingDeps_2512_);
v___x_2515_ = lean_st_ref_get(v___y_2504_);
v_traceState_2516_ = lean_ctor_get(v___x_2515_, 4);
lean_inc_ref(v_traceState_2516_);
lean_dec(v___x_2515_);
v_traces_2517_ = lean_ctor_get(v_traceState_2516_, 0);
lean_inc_ref(v_traces_2517_);
lean_dec_ref(v_traceState_2516_);
v___x_2518_ = l_Lean_PersistentArray_toArray___redArg(v_traces_2517_);
lean_dec_ref(v_traces_2517_);
v_sz_2519_ = lean_array_size(v___x_2518_);
v___x_2520_ = ((size_t)0ULL);
v___x_2521_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5_spec__6(v_sz_2519_, v___x_2520_, v___x_2518_);
v_msg_2522_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_2522_, 0, v_data_2498_);
lean_ctor_set(v_msg_2522_, 1, v_msg_2500_);
lean_ctor_set(v_msg_2522_, 2, v___x_2521_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0_spec__0(v_msg_2522_, v___y_2501_, v___y_2502_, v___x_2514_, v___y_2504_);
v___y_2523_ = _res.v0;
v___y_2524_ = _res.v1;
}
lean_dec_ref_known(v___x_2514_, 3);
v___x_2525_ = lean_st_ref_take(v___y_2504_);
v_traceState_2526_ = lean_ctor_get(v___x_2525_, 4);
v_env_2527_ = lean_ctor_get(v___x_2525_, 0);
v_nextMacroScope_2528_ = lean_ctor_get(v___x_2525_, 1);
v_ngen_2529_ = lean_ctor_get(v___x_2525_, 2);
v_auxDeclNGen_2530_ = lean_ctor_get(v___x_2525_, 3);
v_cache_2531_ = lean_ctor_get(v___x_2525_, 5);
v_recordedDeps_2532_ = lean_ctor_get(v___x_2525_, 6);
v_messages_2533_ = lean_ctor_get(v___x_2525_, 7);
v_infoState_2534_ = lean_ctor_get(v___x_2525_, 8);
v_snapshotTasks_2535_ = lean_ctor_get(v___x_2525_, 9);
v_isSharedCheck_2556_ = !lean_is_exclusive(v___x_2525_);
if (v_isSharedCheck_2556_ == 0)
{
v___x_2537_ = v___x_2525_;
v_isShared_2538_ = v_isSharedCheck_2556_;
goto v_resetjp_2536_;
}
else
{
lean_inc(v_snapshotTasks_2535_);
lean_inc(v_infoState_2534_);
lean_inc(v_messages_2533_);
lean_inc(v_recordedDeps_2532_);
lean_inc(v_cache_2531_);
lean_inc(v_traceState_2526_);
lean_inc(v_auxDeclNGen_2530_);
lean_inc(v_ngen_2529_);
lean_inc(v_nextMacroScope_2528_);
lean_inc(v_env_2527_);
lean_dec(v___x_2525_);
v___x_2537_ = lean_box(0);
v_isShared_2538_ = v_isSharedCheck_2556_;
goto v_resetjp_2536_;
}
v_resetjp_2536_:
{
uint64_t v_tid_2539_; lean_object* v___x_2541_; uint8_t v_isShared_2542_; uint8_t v_isSharedCheck_2554_; 
v_tid_2539_ = lean_ctor_get_uint64(v_traceState_2526_, sizeof(void*)*1);
v_isSharedCheck_2554_ = !lean_is_exclusive(v_traceState_2526_);
if (v_isSharedCheck_2554_ == 0)
{
lean_object* v_unused_2555_; 
v_unused_2555_ = lean_ctor_get(v_traceState_2526_, 0);
lean_dec(v_unused_2555_);
v___x_2541_ = v_traceState_2526_;
v_isShared_2542_ = v_isSharedCheck_2554_;
goto v_resetjp_2540_;
}
else
{
lean_dec(v_traceState_2526_);
v___x_2541_ = lean_box(0);
v_isShared_2542_ = v_isSharedCheck_2554_;
goto v_resetjp_2540_;
}
v_resetjp_2540_:
{
lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2547_; 
v___x_2543_ = lean_box(0);
v___x_2544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2544_, 0, v_ref_2499_);
lean_ctor_set(v___x_2544_, 1, v___y_2523_);
v___x_2545_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_2497_, v___x_2544_);
if (v_isShared_2542_ == 0)
{
lean_ctor_set(v___x_2541_, 0, v___x_2545_);
v___x_2547_ = v___x_2541_;
goto v_reusejp_2546_;
}
else
{
lean_object* v_reuseFailAlloc_2553_; 
v_reuseFailAlloc_2553_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2553_, 0, v___x_2545_);
lean_ctor_set_uint64(v_reuseFailAlloc_2553_, sizeof(void*)*1, v_tid_2539_);
v___x_2547_ = v_reuseFailAlloc_2553_;
goto v_reusejp_2546_;
}
v_reusejp_2546_:
{
lean_object* v___x_2549_; 
if (v_isShared_2538_ == 0)
{
lean_ctor_set(v___x_2537_, 4, v___x_2547_);
v___x_2549_ = v___x_2537_;
goto v_reusejp_2548_;
}
else
{
lean_object* v_reuseFailAlloc_2552_; 
v_reuseFailAlloc_2552_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2552_, 0, v_env_2527_);
lean_ctor_set(v_reuseFailAlloc_2552_, 1, v_nextMacroScope_2528_);
lean_ctor_set(v_reuseFailAlloc_2552_, 2, v_ngen_2529_);
lean_ctor_set(v_reuseFailAlloc_2552_, 3, v_auxDeclNGen_2530_);
lean_ctor_set(v_reuseFailAlloc_2552_, 4, v___x_2547_);
lean_ctor_set(v_reuseFailAlloc_2552_, 5, v_cache_2531_);
lean_ctor_set(v_reuseFailAlloc_2552_, 6, v_recordedDeps_2532_);
lean_ctor_set(v_reuseFailAlloc_2552_, 7, v_messages_2533_);
lean_ctor_set(v_reuseFailAlloc_2552_, 8, v_infoState_2534_);
lean_ctor_set(v_reuseFailAlloc_2552_, 9, v_snapshotTasks_2535_);
v___x_2549_ = v_reuseFailAlloc_2552_;
goto v_reusejp_2548_;
}
v_reusejp_2548_:
{
lean_object* v___x_2550_; uint8_t v_tag_2551_; 
v___x_2550_ = lean_st_ref_put(v___y_2504_, v___x_2549_);
v_tag_2551_ = 0;
struct lean_results_1 _res = {v___x_2543_, v_tag_2551_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5___redArg___boxed(lean_object* v_oldTraces_2557_, lean_object* v_data_2558_, lean_object* v_ref_2559_, lean_object* v_msg_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_, lean_object* v___y_2563_, lean_object* v___y_2564_, lean_object* v___y_2565_){
_start:
{
lean_object* v_res_2566_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5___redArg(v_oldTraces_2557_, v_data_2558_, v_ref_2559_, v_msg_2560_, v___y_2561_, v___y_2562_, v___y_2563_, v___y_2564_);
v_res_2566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2566_, 0, _res.v0);
}
lean_dec(v___y_2564_);
lean_dec_ref(v___y_2563_);
lean_dec(v___y_2562_);
lean_dec_ref(v___y_2561_);
return v_res_2566_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__6___redArg(lean_object* v_x_2567_){
_start:
{
if (lean_ptr_tag(v_x_2567_) == 0)
{
lean_object* v_a_2569_; uint8_t v_tag_2570_; 
v_a_2569_ = lean_ctor_get(v_x_2567_, 0);
v_tag_2570_ = 1;
lean_inc(v_a_2569_);
struct lean_results_1 _res = {v_a_2569_, v_tag_2570_};
return _res;
}
else
{
lean_object* v_a_2571_; uint8_t v_tag_2572_; 
v_a_2571_ = lean_ctor_get(v_x_2567_, 0);
v_tag_2572_ = 0;
lean_inc(v_a_2571_);
struct lean_results_1 _res = {v_a_2571_, v_tag_2572_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__6___redArg___boxed(lean_object* v_x_2573_, lean_object* v___y_2574_){
_start:
{
lean_object* v_res_2575_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__6___redArg(v_x_2573_);
v_res_2575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2575_, 0, _res.v0);
}
lean_dec_ref(v_x_2573_);
return v_res_2575_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4___closed__1(void){
_start:
{
lean_object* v___x_2577_; lean_object* v___x_2578_; 
v___x_2577_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4___closed__0));
v___x_2578_ = l_Lean_stringToMessageData(v___x_2577_);
return v___x_2578_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4(lean_object* v_cls_2579_, uint8_t v_collapsed_2580_, lean_object* v_tag_2581_, lean_object* v_opts_2582_, uint8_t v_clsEnabled_2583_, lean_object* v_oldTraces_2584_, lean_object* v_msg_2585_, lean_object* v_resStartStop_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_, lean_object* v___y_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_){
_start:
{
lean_object* v_fst_2599_; lean_object* v_snd_2600_; lean_object* v___y_2602_; lean_object* v___y_2603_; lean_object* v_data_2604_; lean_object* v_fst_2609_; lean_object* v_snd_2610_; lean_object* v___x_2611_; uint8_t v___x_2612_; lean_object* v___y_2614_; lean_object* v_a_2615_; uint8_t v___y_2630_; double v___y_2663_; 
v_fst_2599_ = lean_ctor_get(v_resStartStop_2586_, 0);
lean_inc(v_fst_2599_);
v_snd_2600_ = lean_ctor_get(v_resStartStop_2586_, 1);
lean_inc(v_snd_2600_);
lean_dec_ref(v_resStartStop_2586_);
v_fst_2609_ = lean_ctor_get(v_snd_2600_, 0);
lean_inc(v_fst_2609_);
v_snd_2610_ = lean_ctor_get(v_snd_2600_, 1);
lean_inc(v_snd_2610_);
lean_dec(v_snd_2600_);
v___x_2611_ = l_Lean_trace_profiler;
v___x_2612_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__3(v_opts_2582_, v___x_2611_);
if (v___x_2612_ == 0)
{
v___y_2630_ = v___x_2612_;
goto v___jp_2629_;
}
else
{
lean_object* v___x_2668_; uint8_t v___x_2669_; 
v___x_2668_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2669_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__3(v_opts_2582_, v___x_2668_);
if (v___x_2669_ == 0)
{
lean_object* v___x_2670_; lean_object* v___x_2671_; double v___x_2672_; double v___x_2673_; double v___x_2674_; 
v___x_2670_ = l_Lean_trace_profiler_threshold;
v___x_2671_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__8(v_opts_2582_, v___x_2670_);
v___x_2672_ = lean_float_of_nat(v___x_2671_);
lean_dec(v___x_2671_);
v___x_2673_ = lean_float_of_bits(4652007308841189376ULL);
v___x_2674_ = lean_float_div(v___x_2672_, v___x_2673_);
v___y_2663_ = v___x_2674_;
goto v___jp_2662_;
}
else
{
lean_object* v___x_2675_; lean_object* v___x_2676_; double v___x_2677_; 
v___x_2675_ = l_Lean_trace_profiler_threshold;
v___x_2676_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__8(v_opts_2582_, v___x_2675_);
v___x_2677_ = lean_float_of_nat(v___x_2676_);
lean_dec(v___x_2676_);
v___y_2663_ = v___x_2677_;
goto v___jp_2662_;
}
}
v___jp_2601_:
{
lean_object* v___y_2605_; uint8_t v___y_2606_; 
lean_inc(v___y_2603_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5___redArg(v_oldTraces_2584_, v_data_2604_, v___y_2603_, v___y_2602_, v___y_2594_, v___y_2595_, v___y_2596_, v___y_2597_);
v___y_2605_ = _res.v0;
v___y_2606_ = _res.v1;
}
if (v___y_2606_ == 0)
{
lean_object* v___y_2607_; uint8_t v___y_2608_; 
lean_dec(v___y_2605_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__6___redArg(v_fst_2599_);
v___y_2607_ = _res.v0;
v___y_2608_ = _res.v1;
}
lean_dec(v_fst_2599_);
struct lean_results_1 _res = {v___y_2607_, v___y_2608_};
return _res;
}
else
{
lean_dec(v_fst_2599_);
struct lean_results_1 _res = {v___y_2605_, v___y_2606_};
return _res;
}
}
v___jp_2613_:
{
uint8_t v_result_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; double v___x_2619_; lean_object* v_data_2620_; 
v_result_2616_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__7(v_fst_2599_);
v___x_2617_ = lean_box(v_result_2616_);
v___x_2618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2618_, 0, v___x_2617_);
v___x_2619_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_2581_);
lean_inc_ref(v___x_2618_);
lean_inc(v_cls_2579_);
v_data_2620_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2620_, 0, v_cls_2579_);
lean_ctor_set(v_data_2620_, 1, v___x_2618_);
lean_ctor_set(v_data_2620_, 2, v_tag_2581_);
lean_ctor_set_float(v_data_2620_, sizeof(void*)*3, v___x_2619_);
lean_ctor_set_float(v_data_2620_, sizeof(void*)*3 + 8, v___x_2619_);
lean_ctor_set_uint8(v_data_2620_, sizeof(void*)*3 + 16, v_collapsed_2580_);
if (v___x_2612_ == 0)
{
lean_dec_ref_known(v___x_2618_, 1);
lean_dec(v_snd_2610_);
lean_dec(v_fst_2609_);
lean_dec_ref(v_tag_2581_);
lean_dec(v_cls_2579_);
v___y_2602_ = v_a_2615_;
v___y_2603_ = v___y_2614_;
v_data_2604_ = v_data_2620_;
goto v___jp_2601_;
}
else
{
lean_object* v_data_2621_; double v___x_2622_; double v___x_2623_; 
lean_dec_ref_known(v_data_2620_, 3);
v_data_2621_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2621_, 0, v_cls_2579_);
lean_ctor_set(v_data_2621_, 1, v___x_2618_);
lean_ctor_set(v_data_2621_, 2, v_tag_2581_);
v___x_2622_ = lean_unbox_float(v_fst_2609_);
lean_dec(v_fst_2609_);
lean_ctor_set_float(v_data_2621_, sizeof(void*)*3, v___x_2622_);
v___x_2623_ = lean_unbox_float(v_snd_2610_);
lean_dec(v_snd_2610_);
lean_ctor_set_float(v_data_2621_, sizeof(void*)*3 + 8, v___x_2623_);
lean_ctor_set_uint8(v_data_2621_, sizeof(void*)*3 + 16, v_collapsed_2580_);
v___y_2602_ = v_a_2615_;
v___y_2603_ = v___y_2614_;
v_data_2604_ = v_data_2621_;
goto v___jp_2601_;
}
}
v___jp_2624_:
{
lean_object* v_ref_2625_; lean_object* v___x_2626_; 
v_ref_2625_ = lean_ctor_get(v___y_2596_, 2);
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
lean_inc(v_fst_2599_);
v___x_2626_ = lean_apply_13(v_msg_2585_, v_fst_2599_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_, v___y_2593_, v___y_2594_, v___y_2595_, v___y_2596_, v___y_2597_, lean_box(0));
if (lean_ptr_tag(v___x_2626_) == 0)
{
lean_object* v_a_2627_; 
v_a_2627_ = lean_ctor_get(v___x_2626_, 0);
lean_inc(v_a_2627_);
lean_dec_ref_known(v___x_2626_, 1);
v___y_2614_ = v_ref_2625_;
v_a_2615_ = v_a_2627_;
goto v___jp_2613_;
}
else
{
lean_object* v___x_2628_; 
lean_dec_ref_known(v___x_2626_, 1);
v___x_2628_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4___closed__1);
v___y_2614_ = v_ref_2625_;
v_a_2615_ = v___x_2628_;
goto v___jp_2613_;
}
}
v___jp_2629_:
{
if (v_clsEnabled_2583_ == 0)
{
if (v___y_2630_ == 0)
{
lean_object* v___x_2631_; lean_object* v_traceState_2632_; lean_object* v_env_2633_; lean_object* v_nextMacroScope_2634_; lean_object* v_ngen_2635_; lean_object* v_auxDeclNGen_2636_; lean_object* v_cache_2637_; lean_object* v_recordedDeps_2638_; lean_object* v_messages_2639_; lean_object* v_infoState_2640_; lean_object* v_snapshotTasks_2641_; lean_object* v___x_2643_; uint8_t v_isShared_2644_; uint8_t v_isSharedCheck_2661_; 
lean_dec(v_snd_2610_);
lean_dec(v_fst_2609_);
lean_dec_ref(v_msg_2585_);
lean_dec_ref(v_tag_2581_);
lean_dec(v_cls_2579_);
v___x_2631_ = lean_st_ref_take(v___y_2597_);
v_traceState_2632_ = lean_ctor_get(v___x_2631_, 4);
v_env_2633_ = lean_ctor_get(v___x_2631_, 0);
v_nextMacroScope_2634_ = lean_ctor_get(v___x_2631_, 1);
v_ngen_2635_ = lean_ctor_get(v___x_2631_, 2);
v_auxDeclNGen_2636_ = lean_ctor_get(v___x_2631_, 3);
v_cache_2637_ = lean_ctor_get(v___x_2631_, 5);
v_recordedDeps_2638_ = lean_ctor_get(v___x_2631_, 6);
v_messages_2639_ = lean_ctor_get(v___x_2631_, 7);
v_infoState_2640_ = lean_ctor_get(v___x_2631_, 8);
v_snapshotTasks_2641_ = lean_ctor_get(v___x_2631_, 9);
v_isSharedCheck_2661_ = !lean_is_exclusive(v___x_2631_);
if (v_isSharedCheck_2661_ == 0)
{
v___x_2643_ = v___x_2631_;
v_isShared_2644_ = v_isSharedCheck_2661_;
goto v_resetjp_2642_;
}
else
{
lean_inc(v_snapshotTasks_2641_);
lean_inc(v_infoState_2640_);
lean_inc(v_messages_2639_);
lean_inc(v_recordedDeps_2638_);
lean_inc(v_cache_2637_);
lean_inc(v_traceState_2632_);
lean_inc(v_auxDeclNGen_2636_);
lean_inc(v_ngen_2635_);
lean_inc(v_nextMacroScope_2634_);
lean_inc(v_env_2633_);
lean_dec(v___x_2631_);
v___x_2643_ = lean_box(0);
v_isShared_2644_ = v_isSharedCheck_2661_;
goto v_resetjp_2642_;
}
v_resetjp_2642_:
{
uint64_t v_tid_2645_; lean_object* v_traces_2646_; lean_object* v___x_2648_; uint8_t v_isShared_2649_; uint8_t v_isSharedCheck_2660_; 
v_tid_2645_ = lean_ctor_get_uint64(v_traceState_2632_, sizeof(void*)*1);
v_traces_2646_ = lean_ctor_get(v_traceState_2632_, 0);
v_isSharedCheck_2660_ = !lean_is_exclusive(v_traceState_2632_);
if (v_isSharedCheck_2660_ == 0)
{
v___x_2648_ = v_traceState_2632_;
v_isShared_2649_ = v_isSharedCheck_2660_;
goto v_resetjp_2647_;
}
else
{
lean_inc(v_traces_2646_);
lean_dec(v_traceState_2632_);
v___x_2648_ = lean_box(0);
v_isShared_2649_ = v_isSharedCheck_2660_;
goto v_resetjp_2647_;
}
v_resetjp_2647_:
{
lean_object* v___x_2650_; lean_object* v___x_2652_; 
v___x_2650_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_2584_, v_traces_2646_);
lean_dec_ref(v_traces_2646_);
if (v_isShared_2649_ == 0)
{
lean_ctor_set(v___x_2648_, 0, v___x_2650_);
v___x_2652_ = v___x_2648_;
goto v_reusejp_2651_;
}
else
{
lean_object* v_reuseFailAlloc_2659_; 
v_reuseFailAlloc_2659_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2659_, 0, v___x_2650_);
lean_ctor_set_uint64(v_reuseFailAlloc_2659_, sizeof(void*)*1, v_tid_2645_);
v___x_2652_ = v_reuseFailAlloc_2659_;
goto v_reusejp_2651_;
}
v_reusejp_2651_:
{
lean_object* v___x_2654_; 
if (v_isShared_2644_ == 0)
{
lean_ctor_set(v___x_2643_, 4, v___x_2652_);
v___x_2654_ = v___x_2643_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2658_; 
v_reuseFailAlloc_2658_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2658_, 0, v_env_2633_);
lean_ctor_set(v_reuseFailAlloc_2658_, 1, v_nextMacroScope_2634_);
lean_ctor_set(v_reuseFailAlloc_2658_, 2, v_ngen_2635_);
lean_ctor_set(v_reuseFailAlloc_2658_, 3, v_auxDeclNGen_2636_);
lean_ctor_set(v_reuseFailAlloc_2658_, 4, v___x_2652_);
lean_ctor_set(v_reuseFailAlloc_2658_, 5, v_cache_2637_);
lean_ctor_set(v_reuseFailAlloc_2658_, 6, v_recordedDeps_2638_);
lean_ctor_set(v_reuseFailAlloc_2658_, 7, v_messages_2639_);
lean_ctor_set(v_reuseFailAlloc_2658_, 8, v_infoState_2640_);
lean_ctor_set(v_reuseFailAlloc_2658_, 9, v_snapshotTasks_2641_);
v___x_2654_ = v_reuseFailAlloc_2658_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
lean_object* v___x_2655_; lean_object* v___y_2656_; uint8_t v___y_2657_; 
v___x_2655_ = lean_st_ref_put(v___y_2597_, v___x_2654_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__6___redArg(v_fst_2599_);
v___y_2656_ = _res.v0;
v___y_2657_ = _res.v1;
}
lean_dec(v_fst_2599_);
struct lean_results_1 _res = {v___y_2656_, v___y_2657_};
return _res;
}
}
}
}
}
else
{
goto v___jp_2624_;
}
}
else
{
goto v___jp_2624_;
}
}
v___jp_2662_:
{
double v___x_2664_; double v___x_2665_; double v___x_2666_; uint8_t v___x_2667_; 
v___x_2664_ = lean_unbox_float(v_snd_2610_);
v___x_2665_ = lean_unbox_float(v_fst_2609_);
v___x_2666_ = lean_float_sub(v___x_2664_, v___x_2665_);
v___x_2667_ = lean_float_decLt(v___y_2663_, v___x_2666_);
v___y_2630_ = v___x_2667_;
goto v___jp_2629_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4___boxed(lean_object** _args){
lean_object* v_cls_2678_ = _args[0];
lean_object* v_collapsed_2679_ = _args[1];
lean_object* v_tag_2680_ = _args[2];
lean_object* v_opts_2681_ = _args[3];
lean_object* v_clsEnabled_2682_ = _args[4];
lean_object* v_oldTraces_2683_ = _args[5];
lean_object* v_msg_2684_ = _args[6];
lean_object* v_resStartStop_2685_ = _args[7];
lean_object* v___y_2686_ = _args[8];
lean_object* v___y_2687_ = _args[9];
lean_object* v___y_2688_ = _args[10];
lean_object* v___y_2689_ = _args[11];
lean_object* v___y_2690_ = _args[12];
lean_object* v___y_2691_ = _args[13];
lean_object* v___y_2692_ = _args[14];
lean_object* v___y_2693_ = _args[15];
lean_object* v___y_2694_ = _args[16];
lean_object* v___y_2695_ = _args[17];
lean_object* v___y_2696_ = _args[18];
lean_object* v___y_2697_ = _args[19];
_start:
{
uint8_t v_collapsed_boxed_2698_; uint8_t v_clsEnabled_boxed_2699_; lean_object* v_res_2700_; 
v_collapsed_boxed_2698_ = lean_unbox(v_collapsed_2679_);
v_clsEnabled_boxed_2699_ = lean_unbox(v_clsEnabled_2682_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4(v_cls_2678_, v_collapsed_boxed_2698_, v_tag_2680_, v_opts_2681_, v_clsEnabled_boxed_2699_, v_oldTraces_2683_, v_msg_2684_, v_resStartStop_2685_, v___y_2686_, v___y_2687_, v___y_2688_, v___y_2689_, v___y_2690_, v___y_2691_, v___y_2692_, v___y_2693_, v___y_2694_, v___y_2695_, v___y_2696_);
v_res_2700_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2700_, 0, _res.v0);
}
lean_dec(v___y_2696_);
lean_dec_ref(v___y_2695_);
lean_dec(v___y_2694_);
lean_dec_ref(v___y_2693_);
lean_dec(v___y_2692_);
lean_dec_ref(v___y_2691_);
lean_dec(v___y_2690_);
lean_dec_ref(v___y_2689_);
lean_dec(v___y_2688_);
lean_dec(v___y_2687_);
lean_dec_ref(v___y_2686_);
lean_dec_ref(v_opts_2681_);
return v_res_2700_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___redArg(lean_object* v_cls_2704_, lean_object* v_msg_2705_, lean_object* v___y_2706_, lean_object* v___y_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_){
_start:
{
lean_object* v_ref_2711_; lean_object* v___y_2712_; uint8_t v___y_2713_; lean_object* v___x_2714_; lean_object* v_traceState_2715_; lean_object* v_env_2716_; lean_object* v_nextMacroScope_2717_; lean_object* v_ngen_2718_; lean_object* v_auxDeclNGen_2719_; lean_object* v_cache_2720_; lean_object* v_recordedDeps_2721_; lean_object* v_messages_2722_; lean_object* v_infoState_2723_; lean_object* v_snapshotTasks_2724_; lean_object* v___x_2726_; uint8_t v_isShared_2727_; uint8_t v_isSharedCheck_2752_; 
v_ref_2711_ = lean_ctor_get(v___y_2708_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_symByContradiction_spec__0_spec__0(v_msg_2705_, v___y_2706_, v___y_2707_, v___y_2708_, v___y_2709_);
v___y_2712_ = _res.v0;
v___y_2713_ = _res.v1;
}
v___x_2714_ = lean_st_ref_take(v___y_2709_);
v_traceState_2715_ = lean_ctor_get(v___x_2714_, 4);
v_env_2716_ = lean_ctor_get(v___x_2714_, 0);
v_nextMacroScope_2717_ = lean_ctor_get(v___x_2714_, 1);
v_ngen_2718_ = lean_ctor_get(v___x_2714_, 2);
v_auxDeclNGen_2719_ = lean_ctor_get(v___x_2714_, 3);
v_cache_2720_ = lean_ctor_get(v___x_2714_, 5);
v_recordedDeps_2721_ = lean_ctor_get(v___x_2714_, 6);
v_messages_2722_ = lean_ctor_get(v___x_2714_, 7);
v_infoState_2723_ = lean_ctor_get(v___x_2714_, 8);
v_snapshotTasks_2724_ = lean_ctor_get(v___x_2714_, 9);
v_isSharedCheck_2752_ = !lean_is_exclusive(v___x_2714_);
if (v_isSharedCheck_2752_ == 0)
{
v___x_2726_ = v___x_2714_;
v_isShared_2727_ = v_isSharedCheck_2752_;
goto v_resetjp_2725_;
}
else
{
lean_inc(v_snapshotTasks_2724_);
lean_inc(v_infoState_2723_);
lean_inc(v_messages_2722_);
lean_inc(v_recordedDeps_2721_);
lean_inc(v_cache_2720_);
lean_inc(v_traceState_2715_);
lean_inc(v_auxDeclNGen_2719_);
lean_inc(v_ngen_2718_);
lean_inc(v_nextMacroScope_2717_);
lean_inc(v_env_2716_);
lean_dec(v___x_2714_);
v___x_2726_ = lean_box(0);
v_isShared_2727_ = v_isSharedCheck_2752_;
goto v_resetjp_2725_;
}
v_resetjp_2725_:
{
uint64_t v_tid_2728_; lean_object* v_traces_2729_; lean_object* v___x_2731_; uint8_t v_isShared_2732_; uint8_t v_isSharedCheck_2751_; 
v_tid_2728_ = lean_ctor_get_uint64(v_traceState_2715_, sizeof(void*)*1);
v_traces_2729_ = lean_ctor_get(v_traceState_2715_, 0);
v_isSharedCheck_2751_ = !lean_is_exclusive(v_traceState_2715_);
if (v_isSharedCheck_2751_ == 0)
{
v___x_2731_ = v_traceState_2715_;
v_isShared_2732_ = v_isSharedCheck_2751_;
goto v_resetjp_2730_;
}
else
{
lean_inc(v_traces_2729_);
lean_dec(v_traceState_2715_);
v___x_2731_ = lean_box(0);
v_isShared_2732_ = v_isSharedCheck_2751_;
goto v_resetjp_2730_;
}
v_resetjp_2730_:
{
lean_object* v___x_2733_; lean_object* v___x_2734_; double v___x_2735_; uint8_t v___x_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2744_; 
v___x_2733_ = lean_box(0);
v___x_2734_ = lean_box(0);
v___x_2735_ = lean_float_of_bits(0ULL);
v___x_2736_ = 0;
v___x_2737_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___redArg___closed__0));
v___x_2738_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2738_, 0, v_cls_2704_);
lean_ctor_set(v___x_2738_, 1, v___x_2734_);
lean_ctor_set(v___x_2738_, 2, v___x_2737_);
lean_ctor_set_float(v___x_2738_, sizeof(void*)*3, v___x_2735_);
lean_ctor_set_float(v___x_2738_, sizeof(void*)*3 + 8, v___x_2735_);
lean_ctor_set_uint8(v___x_2738_, sizeof(void*)*3 + 16, v___x_2736_);
v___x_2739_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___redArg___closed__1));
v___x_2740_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2740_, 0, v___x_2738_);
lean_ctor_set(v___x_2740_, 1, v___y_2712_);
lean_ctor_set(v___x_2740_, 2, v___x_2739_);
lean_inc(v_ref_2711_);
v___x_2741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2741_, 0, v_ref_2711_);
lean_ctor_set(v___x_2741_, 1, v___x_2740_);
v___x_2742_ = l_Lean_PersistentArray_push___redArg(v_traces_2729_, v___x_2741_);
if (v_isShared_2732_ == 0)
{
lean_ctor_set(v___x_2731_, 0, v___x_2742_);
v___x_2744_ = v___x_2731_;
goto v_reusejp_2743_;
}
else
{
lean_object* v_reuseFailAlloc_2750_; 
v_reuseFailAlloc_2750_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2750_, 0, v___x_2742_);
lean_ctor_set_uint64(v_reuseFailAlloc_2750_, sizeof(void*)*1, v_tid_2728_);
v___x_2744_ = v_reuseFailAlloc_2750_;
goto v_reusejp_2743_;
}
v_reusejp_2743_:
{
lean_object* v___x_2746_; 
if (v_isShared_2727_ == 0)
{
lean_ctor_set(v___x_2726_, 4, v___x_2744_);
v___x_2746_ = v___x_2726_;
goto v_reusejp_2745_;
}
else
{
lean_object* v_reuseFailAlloc_2749_; 
v_reuseFailAlloc_2749_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2749_, 0, v_env_2716_);
lean_ctor_set(v_reuseFailAlloc_2749_, 1, v_nextMacroScope_2717_);
lean_ctor_set(v_reuseFailAlloc_2749_, 2, v_ngen_2718_);
lean_ctor_set(v_reuseFailAlloc_2749_, 3, v_auxDeclNGen_2719_);
lean_ctor_set(v_reuseFailAlloc_2749_, 4, v___x_2744_);
lean_ctor_set(v_reuseFailAlloc_2749_, 5, v_cache_2720_);
lean_ctor_set(v_reuseFailAlloc_2749_, 6, v_recordedDeps_2721_);
lean_ctor_set(v_reuseFailAlloc_2749_, 7, v_messages_2722_);
lean_ctor_set(v_reuseFailAlloc_2749_, 8, v_infoState_2723_);
lean_ctor_set(v_reuseFailAlloc_2749_, 9, v_snapshotTasks_2724_);
v___x_2746_ = v_reuseFailAlloc_2749_;
goto v_reusejp_2745_;
}
v_reusejp_2745_:
{
lean_object* v___x_2747_; uint8_t v_tag_2748_; 
v___x_2747_ = lean_st_ref_put(v___y_2709_, v___x_2746_);
v_tag_2748_ = 0;
struct lean_results_1 _res = {v___x_2733_, v_tag_2748_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___redArg___boxed(lean_object* v_cls_2753_, lean_object* v_msg_2754_, lean_object* v___y_2755_, lean_object* v___y_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_, lean_object* v___y_2759_){
_start:
{
lean_object* v_res_2760_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___redArg(v_cls_2753_, v_msg_2754_, v___y_2755_, v___y_2756_, v___y_2757_, v___y_2758_);
v_res_2760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2760_, 0, _res.v0);
}
lean_dec(v___y_2758_);
lean_dec_ref(v___y_2757_);
lean_dec(v___y_2756_);
lean_dec_ref(v___y_2755_);
return v_res_2760_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__6(void){
_start:
{
lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; 
v___x_2771_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__3));
v___x_2772_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__5));
v___x_2773_ = l_Lean_Name_append(v___x_2772_, v___x_2771_);
return v___x_2773_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1(lean_object* v_as_2774_, size_t v_i_2775_, size_t v_stop_2776_, lean_object* v_b_2777_, lean_object* v___y_2778_, lean_object* v___y_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_, lean_object* v___y_2788_){
_start:
{
lean_object* v_a_2791_; uint8_t v___x_2798_; 
v___x_2798_ = lean_usize_dec_eq(v_i_2775_, v_stop_2776_);
if (v___x_2798_ == 0)
{
lean_object* v_toCold_2799_; lean_object* v_options_2800_; uint8_t v_hasTrace_2801_; 
v_toCold_2799_ = lean_ctor_get(v___y_2787_, 0);
v_options_2800_ = lean_ctor_get(v_toCold_2799_, 2);
v_hasTrace_2801_ = lean_ctor_get_uint8(v_options_2800_, sizeof(void*)*1);
if (v_hasTrace_2801_ == 0)
{
goto v___jp_2796_;
}
else
{
lean_object* v_inheritedTraceOptions_2802_; lean_object* v___x_2803_; lean_object* v___x_2804_; uint8_t v___x_2805_; 
v_inheritedTraceOptions_2802_ = lean_ctor_get(v_toCold_2799_, 11);
v___x_2803_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__3));
v___x_2804_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__6, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__6);
v___x_2805_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2802_, v_options_2800_, v___x_2804_);
if (v___x_2805_ == 0)
{
goto v___jp_2796_;
}
else
{
lean_object* v___x_2806_; lean_object* v_type_2807_; lean_object* v___x_2808_; lean_object* v___y_2809_; uint8_t v___y_2810_; 
v___x_2806_ = lean_array_uget_borrowed(v_as_2774_, v_i_2775_);
v_type_2807_ = lean_ctor_get(v___x_2806_, 1);
lean_inc_ref(v_type_2807_);
v___x_2808_ = l_Lean_MessageData_ofExpr(v_type_2807_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___redArg(v___x_2803_, v___x_2808_, v___y_2785_, v___y_2786_, v___y_2787_, v___y_2788_);
v___y_2809_ = _res.v0;
v___y_2810_ = _res.v1;
}
if (v___y_2810_ == 0)
{
v_a_2791_ = v___y_2809_;
goto v___jp_2790_;
}
else
{
struct lean_results_1 _res = {v___y_2809_, v___y_2810_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2811_; 
v_tag_2811_ = 0;
struct lean_results_1 _res = {v_b_2777_, v_tag_2811_};
return _res;
}
v___jp_2790_:
{
size_t v___x_2792_; size_t v___x_2793_; 
v___x_2792_ = ((size_t)1ULL);
v___x_2793_ = lean_usize_add(v_i_2775_, v___x_2792_);
v_i_2775_ = v___x_2793_;
v_b_2777_ = v_a_2791_;
goto _start;
}
v___jp_2796_:
{
lean_object* v___x_2797_; 
v___x_2797_ = lean_box(0);
v_a_2791_ = v___x_2797_;
goto v___jp_2790_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___boxed(lean_object* v_as_2812_, lean_object* v_i_2813_, lean_object* v_stop_2814_, lean_object* v_b_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_){
_start:
{
size_t v_i_boxed_2828_; size_t v_stop_boxed_2829_; lean_object* v_res_2830_; 
v_i_boxed_2828_ = lean_unbox_usize(v_i_2813_);
lean_dec(v_i_2813_);
v_stop_boxed_2829_ = lean_unbox_usize(v_stop_2814_);
lean_dec(v_stop_2814_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1(v_as_2812_, v_i_boxed_2828_, v_stop_boxed_2829_, v_b_2815_, v___y_2816_, v___y_2817_, v___y_2818_, v___y_2819_, v___y_2820_, v___y_2821_, v___y_2822_, v___y_2823_, v___y_2824_, v___y_2825_, v___y_2826_);
v_res_2830_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2830_, 0, _res.v0);
}
lean_dec(v___y_2826_);
lean_dec_ref(v___y_2825_);
lean_dec(v___y_2824_);
lean_dec_ref(v___y_2823_);
lean_dec(v___y_2822_);
lean_dec_ref(v___y_2821_);
lean_dec(v___y_2820_);
lean_dec_ref(v___y_2819_);
lean_dec(v___y_2818_);
lean_dec(v___y_2817_);
lean_dec_ref(v___y_2816_);
lean_dec_ref(v_as_2812_);
return v_res_2830_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1(lean_object* v_as_2831_, size_t v_i_2832_, size_t v_stop_2833_, lean_object* v_b_2834_, lean_object* v___y_2835_, lean_object* v___y_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_, lean_object* v___y_2845_){
_start:
{
lean_object* v_a_2848_; uint8_t v___x_2855_; 
v___x_2855_ = lean_usize_dec_eq(v_i_2832_, v_stop_2833_);
if (v___x_2855_ == 0)
{
lean_object* v_toCold_2856_; lean_object* v_options_2857_; uint8_t v_hasTrace_2858_; 
v_toCold_2856_ = lean_ctor_get(v___y_2844_, 0);
v_options_2857_ = lean_ctor_get(v_toCold_2856_, 2);
v_hasTrace_2858_ = lean_ctor_get_uint8(v_options_2857_, sizeof(void*)*1);
if (v_hasTrace_2858_ == 0)
{
goto v___jp_2853_;
}
else
{
lean_object* v_inheritedTraceOptions_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; uint8_t v___x_2862_; 
v_inheritedTraceOptions_2859_ = lean_ctor_get(v_toCold_2856_, 11);
v___x_2860_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__3));
v___x_2861_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__6, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__6);
v___x_2862_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2859_, v_options_2857_, v___x_2861_);
if (v___x_2862_ == 0)
{
goto v___jp_2853_;
}
else
{
lean_object* v___x_2863_; lean_object* v_type_2864_; lean_object* v___x_2865_; lean_object* v___y_2866_; uint8_t v___y_2867_; 
v___x_2863_ = lean_array_uget_borrowed(v_as_2831_, v_i_2832_);
v_type_2864_ = lean_ctor_get(v___x_2863_, 1);
lean_inc_ref(v_type_2864_);
v___x_2865_ = l_Lean_MessageData_ofExpr(v_type_2864_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___redArg(v___x_2860_, v___x_2865_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_);
v___y_2866_ = _res.v0;
v___y_2867_ = _res.v1;
}
if (v___y_2867_ == 0)
{
v_a_2848_ = v___y_2866_;
goto v___jp_2847_;
}
else
{
struct lean_results_1 _res = {v___y_2866_, v___y_2867_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2868_; 
v_tag_2868_ = 0;
struct lean_results_1 _res = {v_b_2834_, v_tag_2868_};
return _res;
}
v___jp_2847_:
{
size_t v___x_2849_; size_t v___x_2850_; 
v___x_2849_ = ((size_t)1ULL);
v___x_2850_ = lean_usize_add(v_i_2832_, v___x_2849_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1(v_as_2831_, v___x_2850_, v_stop_2833_, v_a_2848_, v___y_2835_, v___y_2836_, v___y_2837_, v___y_2838_, v___y_2839_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_);
}
v___jp_2853_:
{
lean_object* v___x_2854_; 
v___x_2854_ = lean_box(0);
v_a_2848_ = v___x_2854_;
goto v___jp_2847_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1___boxed(lean_object* v_as_2869_, lean_object* v_i_2870_, lean_object* v_stop_2871_, lean_object* v_b_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_, lean_object* v___y_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_){
_start:
{
size_t v_i_boxed_2885_; size_t v_stop_boxed_2886_; lean_object* v_res_2887_; 
v_i_boxed_2885_ = lean_unbox_usize(v_i_2870_);
lean_dec(v_i_2870_);
v_stop_boxed_2886_ = lean_unbox_usize(v_stop_2871_);
lean_dec(v_stop_2871_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1(v_as_2869_, v_i_boxed_2885_, v_stop_boxed_2886_, v_b_2872_, v___y_2873_, v___y_2874_, v___y_2875_, v___y_2876_, v___y_2877_, v___y_2878_, v___y_2879_, v___y_2880_, v___y_2881_, v___y_2882_, v___y_2883_);
v_res_2887_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2887_, 0, _res.v0);
}
lean_dec(v___y_2883_);
lean_dec_ref(v___y_2882_);
lean_dec(v___y_2881_);
lean_dec_ref(v___y_2880_);
lean_dec(v___y_2879_);
lean_dec_ref(v___y_2878_);
lean_dec(v___y_2877_);
lean_dec_ref(v___y_2876_);
lean_dec(v___y_2875_);
lean_dec(v___y_2874_);
lean_dec_ref(v___y_2873_);
lean_dec_ref(v_as_2869_);
return v_res_2887_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps(lean_object* v_a_2889_, lean_object* v_a_2890_, lean_object* v_a_2891_, lean_object* v_a_2892_, lean_object* v_a_2893_, lean_object* v_a_2894_, lean_object* v_a_2895_, lean_object* v_a_2896_, lean_object* v_a_2897_, lean_object* v_a_2898_, lean_object* v_a_2899_){
_start:
{
lean_object* v___f_2901_; lean_object* v___y_2902_; uint8_t v___y_2903_; 
v___f_2901_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps_0__Lean_Meta_Tactic_BVDecide_Normalize_setupTarget(v_a_2889_, v_a_2890_, v_a_2891_, v_a_2892_, v_a_2893_, v_a_2894_, v_a_2895_, v_a_2896_, v_a_2897_, v_a_2898_, v_a_2899_);
v___y_2902_ = _res.v0;
v___y_2903_ = _res.v1;
}
if (v___y_2903_ == 0)
{
if (lean_obj_tag(v___y_2902_) == 1)
{
lean_object* v_val_2904_; lean_object* v___x_2906_; uint8_t v_isShared_2907_; uint8_t v_isSharedCheck_3013_; 
v_val_2904_ = lean_ctor_get(v___y_2902_, 0);
v_isSharedCheck_3013_ = !lean_is_exclusive(v___y_2902_);
if (v_isSharedCheck_3013_ == 0)
{
v___x_2906_ = v___y_2902_;
v_isShared_2907_ = v_isSharedCheck_3013_;
goto v_resetjp_2905_;
}
else
{
lean_inc(v_val_2904_);
lean_dec(v___y_2902_);
v___x_2906_ = lean_box(0);
v_isShared_2907_ = v_isSharedCheck_3013_;
goto v_resetjp_2905_;
}
v_resetjp_2905_:
{
lean_object* v___y_2928_; lean_object* v_toCold_2931_; lean_object* v_options_2932_; lean_object* v_inheritedTraceOptions_2933_; uint8_t v_hasTrace_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; 
v_toCold_2931_ = lean_ctor_get(v_a_2898_, 0);
v_options_2932_ = lean_ctor_get(v_toCold_2931_, 2);
v_inheritedTraceOptions_2933_ = lean_ctor_get(v_toCold_2931_, 11);
v_hasTrace_2934_ = lean_ctor_get_uint8(v_options_2932_, sizeof(void*)*1);
v___x_2935_ = lean_unsigned_to_nat(0u);
v___x_2936_ = lean_array_get_size(v_val_2904_);
if (v_hasTrace_2934_ == 0)
{
uint8_t v___x_2937_; 
lean_del_object(v___x_2906_);
v___x_2937_ = lean_nat_dec_lt(v___x_2935_, v___x_2936_);
if (v___x_2937_ == 0)
{
goto v___jp_2908_;
}
else
{
lean_object* v___x_2938_; size_t v___x_2939_; size_t v___x_2940_; lean_object* v___x_2941_; 
v___x_2938_ = lean_box(0);
v___x_2939_ = ((size_t)0ULL);
v___x_2940_ = lean_usize_of_nat(v___x_2936_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1(v_val_2904_, v___x_2939_, v___x_2940_, v___x_2938_, v_a_2889_, v_a_2890_, v_a_2891_, v_a_2892_, v_a_2893_, v_a_2894_, v_a_2895_, v_a_2896_, v_a_2897_, v_a_2898_, v_a_2899_);
v___x_2941_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2941_, 0, _res.v0);
}
v___y_2928_ = v___x_2941_;
goto v___jp_2927_;
}
}
else
{
lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; uint8_t v___x_2945_; lean_object* v___y_2947_; lean_object* v___y_2948_; lean_object* v_a_2949_; lean_object* v___y_2962_; lean_object* v___y_2963_; lean_object* v_a_2964_; lean_object* v___y_2969_; lean_object* v___y_2970_; lean_object* v_a_2971_; lean_object* v___y_2981_; lean_object* v___y_2982_; lean_object* v_a_2983_; 
v___x_2942_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__3));
v___x_2943_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___redArg___closed__0));
v___x_2944_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__6, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1_spec__1___closed__6);
v___x_2945_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2933_, v_options_2932_, v___x_2944_);
if (v___x_2945_ == 0)
{
lean_object* v___x_3006_; uint8_t v___x_3007_; 
v___x_3006_ = l_Lean_trace_profiler;
v___x_3007_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__3(v_options_2932_, v___x_3006_);
if (v___x_3007_ == 0)
{
uint8_t v___x_3008_; 
lean_del_object(v___x_2906_);
v___x_3008_ = lean_nat_dec_lt(v___x_2935_, v___x_2936_);
if (v___x_3008_ == 0)
{
goto v___jp_2908_;
}
else
{
lean_object* v___x_3009_; size_t v___x_3010_; size_t v___x_3011_; lean_object* v___x_3012_; 
v___x_3009_ = lean_box(0);
v___x_3010_ = ((size_t)0ULL);
v___x_3011_ = lean_usize_of_nat(v___x_2936_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1(v_val_2904_, v___x_3010_, v___x_3011_, v___x_3009_, v_a_2889_, v_a_2890_, v_a_2891_, v_a_2892_, v_a_2893_, v_a_2894_, v_a_2895_, v_a_2896_, v_a_2897_, v_a_2898_, v_a_2899_);
v___x_3012_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3012_, 0, _res.v0);
}
v___y_2928_ = v___x_3012_;
goto v___jp_2927_;
}
}
else
{
goto v___jp_2985_;
}
}
else
{
goto v___jp_2985_;
}
v___jp_2946_:
{
lean_object* v___x_2950_; double v___x_2951_; double v___x_2952_; double v___x_2953_; double v___x_2954_; double v___x_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; 
v___x_2950_ = lean_io_mono_nanos_now();
v___x_2951_ = lean_float_of_nat(v___y_2947_);
lean_dec(v___y_2947_);
v___x_2952_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2953_ = lean_float_div(v___x_2951_, v___x_2952_);
v___x_2954_ = lean_float_of_nat(v___x_2950_);
lean_dec(v___x_2950_);
v___x_2955_ = lean_float_div(v___x_2954_, v___x_2952_);
v___x_2956_ = lean_box_float(v___x_2953_);
v___x_2957_ = lean_box_float(v___x_2955_);
v___x_2958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2958_, 0, v___x_2956_);
lean_ctor_set(v___x_2958_, 1, v___x_2957_);
v___x_2959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2959_, 0, v_a_2949_);
lean_ctor_set(v___x_2959_, 1, v___x_2958_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4(v___x_2942_, v_hasTrace_2934_, v___x_2943_, v_options_2932_, v___x_2945_, v___y_2948_, v___f_2901_, v___x_2959_, v_a_2889_, v_a_2890_, v_a_2891_, v_a_2892_, v_a_2893_, v_a_2894_, v_a_2895_, v_a_2896_, v_a_2897_, v_a_2898_, v_a_2899_);
v___x_2960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2960_, 0, _res.v0);
}
v___y_2928_ = v___x_2960_;
goto v___jp_2927_;
}
v___jp_2961_:
{
lean_object* v___x_2966_; 
if (v_isShared_2907_ == 0)
{
lean_ctor_set(v___x_2906_, 0, v_a_2964_);
v___x_2966_ = v___x_2906_;
goto v_reusejp_2965_;
}
else
{
lean_object* v_reuseFailAlloc_2967_; 
v_reuseFailAlloc_2967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2967_, 0, v_a_2964_);
v___x_2966_ = v_reuseFailAlloc_2967_;
goto v_reusejp_2965_;
}
v_reusejp_2965_:
{
v___y_2947_ = v___y_2962_;
v___y_2948_ = v___y_2963_;
v_a_2949_ = v___x_2966_;
goto v___jp_2946_;
}
}
v___jp_2968_:
{
lean_object* v___x_2972_; double v___x_2973_; double v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; 
v___x_2972_ = lean_io_get_num_heartbeats();
v___x_2973_ = lean_float_of_nat(v___y_2969_);
lean_dec(v___y_2969_);
v___x_2974_ = lean_float_of_nat(v___x_2972_);
lean_dec(v___x_2972_);
v___x_2975_ = lean_box_float(v___x_2973_);
v___x_2976_ = lean_box_float(v___x_2974_);
v___x_2977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2977_, 0, v___x_2975_);
lean_ctor_set(v___x_2977_, 1, v___x_2976_);
v___x_2978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2978_, 0, v_a_2971_);
lean_ctor_set(v___x_2978_, 1, v___x_2977_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4(v___x_2942_, v_hasTrace_2934_, v___x_2943_, v_options_2932_, v___x_2945_, v___y_2970_, v___f_2901_, v___x_2978_, v_a_2889_, v_a_2890_, v_a_2891_, v_a_2892_, v_a_2893_, v_a_2894_, v_a_2895_, v_a_2896_, v_a_2897_, v_a_2898_, v_a_2899_);
v___x_2979_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2979_, 0, _res.v0);
}
v___y_2928_ = v___x_2979_;
goto v___jp_2927_;
}
v___jp_2980_:
{
lean_object* v___x_2984_; 
v___x_2984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2984_, 0, v_a_2983_);
v___y_2969_ = v___y_2981_;
v___y_2970_ = v___y_2982_;
v_a_2971_ = v___x_2984_;
goto v___jp_2968_;
}
v___jp_2985_:
{
lean_object* v___y_2986_; uint8_t v___y_2987_; lean_object* v___x_2988_; uint8_t v___x_2989_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__2___redArg(v_a_2899_);
v___y_2986_ = _res.v0;
v___y_2987_ = _res.v1;
}
v___x_2988_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2989_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__3(v_options_2932_, v___x_2988_);
if (v___x_2989_ == 0)
{
lean_object* v___x_2990_; lean_object* v___x_2991_; uint8_t v___x_2992_; 
v___x_2990_ = lean_io_mono_nanos_now();
v___x_2991_ = lean_box(0);
v___x_2992_ = lean_nat_dec_lt(v___x_2935_, v___x_2936_);
if (v___x_2992_ == 0)
{
v___y_2962_ = v___x_2990_;
v___y_2963_ = v___y_2986_;
v_a_2964_ = v___x_2991_;
goto v___jp_2961_;
}
else
{
size_t v___x_2993_; size_t v___x_2994_; lean_object* v___y_2995_; uint8_t v___y_2996_; 
v___x_2993_ = ((size_t)0ULL);
v___x_2994_ = lean_usize_of_nat(v___x_2936_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1(v_val_2904_, v___x_2993_, v___x_2994_, v___x_2991_, v_a_2889_, v_a_2890_, v_a_2891_, v_a_2892_, v_a_2893_, v_a_2894_, v_a_2895_, v_a_2896_, v_a_2897_, v_a_2898_, v_a_2899_);
v___y_2995_ = _res.v0;
v___y_2996_ = _res.v1;
}
if (v___y_2996_ == 0)
{
v___y_2962_ = v___x_2990_;
v___y_2963_ = v___y_2986_;
v_a_2964_ = v___y_2995_;
goto v___jp_2961_;
}
else
{
lean_object* v___x_2997_; 
lean_del_object(v___x_2906_);
v___x_2997_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2997_, 0, v___y_2995_);
v___y_2947_ = v___x_2990_;
v___y_2948_ = v___y_2986_;
v_a_2949_ = v___x_2997_;
goto v___jp_2946_;
}
}
}
else
{
lean_object* v___x_2998_; lean_object* v___x_2999_; uint8_t v___x_3000_; 
lean_del_object(v___x_2906_);
v___x_2998_ = lean_io_get_num_heartbeats();
v___x_2999_ = lean_box(0);
v___x_3000_ = lean_nat_dec_lt(v___x_2935_, v___x_2936_);
if (v___x_3000_ == 0)
{
v___y_2981_ = v___x_2998_;
v___y_2982_ = v___y_2986_;
v_a_2983_ = v___x_2999_;
goto v___jp_2980_;
}
else
{
size_t v___x_3001_; size_t v___x_3002_; lean_object* v___y_3003_; uint8_t v___y_3004_; 
v___x_3001_ = ((size_t)0ULL);
v___x_3002_ = lean_usize_of_nat(v___x_2936_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__1(v_val_2904_, v___x_3001_, v___x_3002_, v___x_2999_, v_a_2889_, v_a_2890_, v_a_2891_, v_a_2892_, v_a_2893_, v_a_2894_, v_a_2895_, v_a_2896_, v_a_2897_, v_a_2898_, v_a_2899_);
v___y_3003_ = _res.v0;
v___y_3004_ = _res.v1;
}
if (v___y_3004_ == 0)
{
v___y_2981_ = v___x_2998_;
v___y_2982_ = v___y_2986_;
v_a_2983_ = v___y_3003_;
goto v___jp_2980_;
}
else
{
lean_object* v___x_3005_; 
v___x_3005_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3005_, 0, v___y_3003_);
v___y_2969_ = v___x_2998_;
v___y_2970_ = v___y_2986_;
v_a_2971_ = v___x_3005_;
goto v___jp_2968_;
}
}
}
}
}
v___jp_2908_:
{
lean_object* v___x_2909_; lean_object* v_caches_2910_; lean_object* v_typeAnalysis_2911_; lean_object* v_target_2912_; uint8_t v_didChange_2913_; lean_object* v_eprBvProblem_2914_; lean_object* v___x_2916_; uint8_t v_isShared_2917_; uint8_t v_isSharedCheck_2925_; 
v___x_2909_ = lean_st_ref_take(v_a_2890_);
v_caches_2910_ = lean_ctor_get(v___x_2909_, 0);
v_typeAnalysis_2911_ = lean_ctor_get(v___x_2909_, 1);
v_target_2912_ = lean_ctor_get(v___x_2909_, 2);
v_didChange_2913_ = lean_ctor_get_uint8(v___x_2909_, sizeof(void*)*5);
v_eprBvProblem_2914_ = lean_ctor_get(v___x_2909_, 4);
v_isSharedCheck_2925_ = !lean_is_exclusive(v___x_2909_);
if (v_isSharedCheck_2925_ == 0)
{
lean_object* v_unused_2926_; 
v_unused_2926_ = lean_ctor_get(v___x_2909_, 3);
lean_dec(v_unused_2926_);
v___x_2916_ = v___x_2909_;
v_isShared_2917_ = v_isSharedCheck_2925_;
goto v_resetjp_2915_;
}
else
{
lean_inc(v_eprBvProblem_2914_);
lean_inc(v_target_2912_);
lean_inc(v_typeAnalysis_2911_);
lean_inc(v_caches_2910_);
lean_dec(v___x_2909_);
v___x_2916_ = lean_box(0);
v_isShared_2917_ = v_isSharedCheck_2925_;
goto v_resetjp_2915_;
}
v_resetjp_2915_:
{
lean_object* v___x_2919_; 
if (v_isShared_2917_ == 0)
{
lean_ctor_set(v___x_2916_, 3, v_val_2904_);
v___x_2919_ = v___x_2916_;
goto v_reusejp_2918_;
}
else
{
lean_object* v_reuseFailAlloc_2924_; 
v_reuseFailAlloc_2924_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_2924_, 0, v_caches_2910_);
lean_ctor_set(v_reuseFailAlloc_2924_, 1, v_typeAnalysis_2911_);
lean_ctor_set(v_reuseFailAlloc_2924_, 2, v_target_2912_);
lean_ctor_set(v_reuseFailAlloc_2924_, 3, v_val_2904_);
lean_ctor_set(v_reuseFailAlloc_2924_, 4, v_eprBvProblem_2914_);
lean_ctor_set_uint8(v_reuseFailAlloc_2924_, sizeof(void*)*5, v_didChange_2913_);
v___x_2919_ = v_reuseFailAlloc_2924_;
goto v_reusejp_2918_;
}
v_reusejp_2918_:
{
lean_object* v___x_2920_; uint8_t v___x_2921_; uint8_t v_tag_2922_; lean_object* v___x_2923_; 
v___x_2920_ = lean_st_ref_put(v_a_2890_, v___x_2919_);
v___x_2921_ = 0;
v_tag_2922_ = 0;
v___x_2923_ = lean_box(v___x_2921_);
struct lean_results_1 _res = {v___x_2923_, v_tag_2922_};
return _res;
}
}
}
v___jp_2927_:
{
if (lean_ptr_tag(v___y_2928_) == 0)
{
lean_dec_ref_known(v___y_2928_, 1);
goto v___jp_2908_;
}
else
{
lean_object* v_a_2929_; uint8_t v_tag_2930_; 
lean_dec(v_val_2904_);
v_a_2929_ = lean_ctor_get(v___y_2928_, 0);
lean_inc(v_a_2929_);
lean_dec_ref_known(v___y_2928_, 1);
v_tag_2930_ = 1;
struct lean_results_1 _res = {v_a_2929_, v_tag_2930_};
return _res;
}
}
}
}
else
{
uint8_t v___x_3014_; uint8_t v_tag_3015_; lean_object* v___x_3016_; 
lean_dec(v___y_2902_);
v___x_3014_ = 1;
v_tag_3015_ = 0;
v___x_3016_ = lean_box(v___x_3014_);
struct lean_results_1 _res = {v___x_3016_, v_tag_3015_};
return _res;
}
}
else
{
uint8_t v_tag_3017_; 
v_tag_3017_ = 1;
struct lean_results_1 _res = {v___y_2902_, v_tag_3017_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps___boxed(lean_object* v_a_3018_, lean_object* v_a_3019_, lean_object* v_a_3020_, lean_object* v_a_3021_, lean_object* v_a_3022_, lean_object* v_a_3023_, lean_object* v_a_3024_, lean_object* v_a_3025_, lean_object* v_a_3026_, lean_object* v_a_3027_, lean_object* v_a_3028_, lean_object* v_a_3029_){
_start:
{
lean_object* v_res_3030_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps(v_a_3018_, v_a_3019_, v_a_3020_, v_a_3021_, v_a_3022_, v_a_3023_, v_a_3024_, v_a_3025_, v_a_3026_, v_a_3027_, v_a_3028_);
v_res_3030_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3030_, 0, _res.v0);
}
lean_dec(v_a_3028_);
lean_dec_ref(v_a_3027_);
lean_dec(v_a_3026_);
lean_dec_ref(v_a_3025_);
lean_dec(v_a_3024_);
lean_dec_ref(v_a_3023_);
lean_dec(v_a_3022_);
lean_dec_ref(v_a_3021_);
lean_dec(v_a_3020_);
lean_dec(v_a_3019_);
lean_dec_ref(v_a_3018_);
return v_res_3030_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0(lean_object* v_cls_3031_, lean_object* v_msg_3032_, lean_object* v___y_3033_, lean_object* v___y_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_, lean_object* v___y_3043_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___redArg(v_cls_3031_, v_msg_3032_, v___y_3040_, v___y_3041_, v___y_3042_, v___y_3043_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0___boxed(lean_object* v_cls_3047_, lean_object* v_msg_3048_, lean_object* v___y_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_, lean_object* v___y_3060_){
_start:
{
lean_object* v_res_3061_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__0(v_cls_3047_, v_msg_3048_, v___y_3049_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_, v___y_3056_, v___y_3057_, v___y_3058_, v___y_3059_);
v_res_3061_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3061_, 0, _res.v0);
}
lean_dec(v___y_3059_);
lean_dec_ref(v___y_3058_);
lean_dec(v___y_3057_);
lean_dec_ref(v___y_3056_);
lean_dec(v___y_3055_);
lean_dec_ref(v___y_3054_);
lean_dec(v___y_3053_);
lean_dec_ref(v___y_3052_);
lean_dec(v___y_3051_);
lean_dec(v___y_3050_);
lean_dec_ref(v___y_3049_);
return v_res_3061_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__6(lean_object* v_00_u03b1_3062_, lean_object* v_x_3063_, lean_object* v___y_3064_, lean_object* v___y_3065_, lean_object* v___y_3066_, lean_object* v___y_3067_, lean_object* v___y_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_, lean_object* v___y_3071_, lean_object* v___y_3072_, lean_object* v___y_3073_, lean_object* v___y_3074_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__6___redArg(v_x_3063_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__6___boxed(lean_object* v_00_u03b1_3078_, lean_object* v_x_3079_, lean_object* v___y_3080_, lean_object* v___y_3081_, lean_object* v___y_3082_, lean_object* v___y_3083_, lean_object* v___y_3084_, lean_object* v___y_3085_, lean_object* v___y_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_, lean_object* v___y_3091_){
_start:
{
lean_object* v_res_3092_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__6(v_00_u03b1_3078_, v_x_3079_, v___y_3080_, v___y_3081_, v___y_3082_, v___y_3083_, v___y_3084_, v___y_3085_, v___y_3086_, v___y_3087_, v___y_3088_, v___y_3089_, v___y_3090_);
v_res_3092_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3092_, 0, _res.v0);
}
lean_dec(v___y_3090_);
lean_dec_ref(v___y_3089_);
lean_dec(v___y_3088_);
lean_dec_ref(v___y_3087_);
lean_dec(v___y_3086_);
lean_dec_ref(v___y_3085_);
lean_dec(v___y_3084_);
lean_dec_ref(v___y_3083_);
lean_dec(v___y_3082_);
lean_dec(v___y_3081_);
lean_dec_ref(v___y_3080_);
lean_dec_ref(v_x_3079_);
return v_res_3092_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5(lean_object* v_oldTraces_3093_, lean_object* v_data_3094_, lean_object* v_ref_3095_, lean_object* v_msg_3096_, lean_object* v___y_3097_, lean_object* v___y_3098_, lean_object* v___y_3099_, lean_object* v___y_3100_, lean_object* v___y_3101_, lean_object* v___y_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_, lean_object* v___y_3107_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5___redArg(v_oldTraces_3093_, v_data_3094_, v_ref_3095_, v_msg_3096_, v___y_3104_, v___y_3105_, v___y_3106_, v___y_3107_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5___boxed(lean_object* v_oldTraces_3111_, lean_object* v_data_3112_, lean_object* v_ref_3113_, lean_object* v_msg_3114_, lean_object* v___y_3115_, lean_object* v___y_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_){
_start:
{
lean_object* v_res_3127_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_collectTargetHyps_spec__4_spec__5(v_oldTraces_3111_, v_data_3112_, v_ref_3113_, v_msg_3114_, v___y_3115_, v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_, v___y_3125_);
v_res_3127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3127_, 0, _res.v0);
}
lean_dec(v___y_3125_);
lean_dec_ref(v___y_3124_);
lean_dec(v___y_3123_);
lean_dec_ref(v___y_3122_);
lean_dec(v___y_3121_);
lean_dec_ref(v___y_3120_);
lean_dec(v___y_3119_);
lean_dec_ref(v___y_3118_);
lean_dec(v___y_3117_);
lean_dec(v___y_3116_);
lean_dec_ref(v___y_3115_);
return v_res_3127_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_FalseOrByContra(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_LitValues(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Grind(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Intro(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_FalseOrByContra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_FalseOrByContra(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_LitValues(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Grind(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Intro(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_FalseOrByContra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_Normalize_CollectHyps(builtin);
}
#ifdef __cplusplus
}
#endif
