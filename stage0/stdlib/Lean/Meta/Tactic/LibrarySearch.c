// Lean compiler output
// Module: Lean.Meta.Tactic.LibrarySearch
// Imports: public import Lean.Meta.LazyDiscrTree public import Lean.Meta.Tactic.SolveByElim public import Lean.Meta.Tactic.Grind.Main public import Lean.Util.Heartbeats import Init.Grind.Util import Init.Try import Lean.Elab.Tactic.Basic import Init.Omega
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
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_getMaxHeartbeats___redArg(lean_object*);
struct lean_results_1 l_Lean_getRemainingHeartbeats___redArg(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkConstWithFreshMVarLevels(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mapForallTelescope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_apply(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_mono_nanos_now();
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
lean_object* lean_io_get_num_heartbeats();
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerInternalExceptionId(lean_object*);
uint8_t l_Lean_instBEqInternalExceptionId_beq(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Linter_isDeprecated(lean_object*, lean_object*);
uint8_t l_Lean_Name_isMetaprogramming(lean_object*);
lean_object* l_Lean_AsyncConstantInfo_toConstantVal(lean_object*);
struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findMatches___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_applySymm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
struct lean_results_1 l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
struct lean_results_1 l_Lean_Meta_SolveByElim_mkAssumptionSet(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_SolveByElim_solveByElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkDefaultParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_main(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_Result_hasFailed(lean_object*);
lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_withDischarge(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_evalTactic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_withSuppressedMessages___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Term_LocalNameIndex_empty;
struct lean_results_1 l_Lean_Elab_Term_TermElabM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
size_t lean_usize_of_nat(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__0_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__0_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__0_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "librarySearch"};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__2_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__0_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(186, 205, 46, 93, 234, 75, 44, 75)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__2_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__2_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(147, 126, 84, 67, 30, 19, 97, 104)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__2_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__2_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__3_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__3_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__3_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__4_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__3_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__4_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__4_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__5_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__5_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__5_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__6_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__4_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__5_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__6_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__6_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__7_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__7_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__7_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__8_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__6_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__7_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__8_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__8_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__9_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__8_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__0_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(195, 68, 87, 56, 63, 220, 109, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__9_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__9_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__10_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "LibrarySearch"};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__10_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__10_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__11_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__9_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__10_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(163, 78, 22, 138, 134, 243, 124, 51)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__11_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__11_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__12_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__11_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(110, 120, 122, 133, 19, 71, 36, 249)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__12_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__12_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__13_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__12_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__5_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(151, 146, 148, 188, 159, 0, 15, 205)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__13_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__13_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__14_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__13_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__7_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(199, 3, 3, 192, 219, 237, 74, 42)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__14_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__14_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__15_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__14_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__10_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(79, 81, 21, 29, 149, 2, 225, 39)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__15_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__15_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__16_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__16_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__16_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__17_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__15_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__16_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(206, 129, 140, 75, 45, 159, 152, 19)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__17_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__17_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__18_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__18_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__18_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__19_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__17_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__18_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(207, 237, 167, 131, 38, 2, 223, 9)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__19_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__19_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__20_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__19_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__5_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(226, 89, 165, 117, 164, 120, 225, 40)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__20_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__20_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__21_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__20_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__7_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(246, 152, 58, 84, 237, 223, 251, 209)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__21_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__21_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__22_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__21_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__0_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(11, 67, 15, 244, 60, 52, 77, 103)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__22_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__22_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__23_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__22_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__10_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(139, 233, 199, 48, 25, 63, 191, 255)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__23_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__23_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__24_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__24_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__25_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__25_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__25_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__26_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__26_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__27_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__27_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__27_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__28_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__28_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__29_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__29_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2____boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__0_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "lemmas"};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__0_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__0_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__0_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(186, 205, 46, 93, 234, 75, 44, 75)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(147, 126, 84, 67, 30, 19, 97, 104)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__0_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(197, 54, 69, 18, 129, 165, 16, 234)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__2_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__23_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),((lean_object*)(((size_t)(472600257) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(154, 223, 28, 58, 97, 218, 116, 222)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__2_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__2_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__3_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__2_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__25_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(53, 33, 63, 88, 40, 222, 1, 43)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__3_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__3_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__4_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__3_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__27_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(117, 161, 124, 21, 15, 207, 112, 94)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__4_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__4_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__5_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__4_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(56, 96, 151, 243, 172, 210, 118, 145)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__5_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__5_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2____boxed(lean_object*);
static const lean_ctor_object l_Lean_Meta_LibrarySearch_grindDischarger___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_LibrarySearch_grindDischarger___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_LibrarySearch_grindDischarger___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_grindDischarger___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_grindDischarger___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LibrarySearch_grindDischarger___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_LibrarySearch_grindDischarger___closed__0 = (const lean_object*)&l_Lean_Meta_LibrarySearch_grindDischarger___closed__0_value;
static const lean_string_object l_Lean_Meta_LibrarySearch_grindDischarger___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Marker"};
static const lean_object* l_Lean_Meta_LibrarySearch_grindDischarger___closed__1 = (const lean_object*)&l_Lean_Meta_LibrarySearch_grindDischarger___closed__1_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_grindDischarger___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__5_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_LibrarySearch_grindDischarger___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LibrarySearch_grindDischarger___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_LibrarySearch_grindDischarger___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_LibrarySearch_grindDischarger___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LibrarySearch_grindDischarger___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_LibrarySearch_grindDischarger___closed__1_value),LEAN_SCALAR_PTR_LITERAL(46, 250, 206, 136, 19, 229, 9, 31)}};
static const lean_object* l_Lean_Meta_LibrarySearch_grindDischarger___closed__2 = (const lean_object*)&l_Lean_Meta_LibrarySearch_grindDischarger___closed__2_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_grindDischarger___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 1, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_LibrarySearch_grindDischarger___closed__3 = (const lean_object*)&l_Lean_Meta_LibrarySearch_grindDischarger___closed__3_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_grindDischarger___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*19 + 40, .m_other = 19, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)(((size_t)(9) << 1) | 1)),((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(100000) << 1) | 1)),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)(((size_t)(10000) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1)),((lean_object*)(((size_t)(16) << 1) | 1)),((lean_object*)(((size_t)(1000) << 1) | 1)),((lean_object*)(((size_t)(1048576) << 1) | 1)),((lean_object*)(((size_t)(10) << 1) | 1)),((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 1, 0, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 1, 1, 1, 0, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 1, 1, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(0, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_LibrarySearch_grindDischarger___closed__4 = (const lean_object*)&l_Lean_Meta_LibrarySearch_grindDischarger___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_grindDischarger(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_grindDischarger___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_LibrarySearch_tryDischarger___lam__1(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___lam__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Try"};
static const lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___closed__0 = (const lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__0_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__5_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__0_value),LEAN_SCALAR_PTR_LITERAL(110, 237, 160, 227, 109, 164, 83, 112)}};
static const lean_ctor_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_LibrarySearch_grindDischarger___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 13, 122, 73, 14, 49, 113, 49)}};
static const lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___closed__1 = (const lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__1_value;
static const lean_closure_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LibrarySearch_tryDischarger___lam__1___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___closed__2 = (const lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__2_value;
static const lean_string_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___closed__3 = (const lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__3_value;
static const lean_string_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "tryTrace"};
static const lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___closed__4 = (const lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__4_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__5_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__0_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__5_value_aux_2),((lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__4_value),LEAN_SCALAR_PTR_LITERAL(222, 128, 230, 128, 87, 180, 97, 21)}};
static const lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___closed__5 = (const lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__5_value;
static const lean_string_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "try\?"};
static const lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___closed__6 = (const lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__6_value;
static const lean_string_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___closed__7 = (const lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__7_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__5_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__0_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__8_value_aux_2),((lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__7_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___closed__8 = (const lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__8_value;
static const lean_string_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___closed__9 = (const lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__9_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__9_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___closed__10 = (const lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__10_value;
static lean_once_cell_t l_Lean_Meta_LibrarySearch_tryDischarger___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___closed__11;
static const lean_array_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___closed__12 = (const lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__12_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_tryDischarger___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*8 + 16, .m_other = 8, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__2_value),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__12_value),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 1, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___closed__13 = (const lean_object*)&l_Lean_Meta_LibrarySearch_tryDischarger___closed__13_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_tryDischarger(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_solveByElim___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_solveByElim___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_solveByElim___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_solveByElim___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "failed"};
static const lean_object* l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_solveByElim___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_solveByElim___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_LibrarySearch_solveByElim___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LibrarySearch_solveByElim___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LibrarySearch_solveByElim___closed__0 = (const lean_object*)&l_Lean_Meta_LibrarySearch_solveByElim___closed__0_value;
static const lean_closure_object l_Lean_Meta_LibrarySearch_solveByElim___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LibrarySearch_solveByElim___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LibrarySearch_solveByElim___closed__1 = (const lean_object*)&l_Lean_Meta_LibrarySearch_solveByElim___closed__1_value;
static const lean_closure_object l_Lean_Meta_LibrarySearch_solveByElim___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LibrarySearch_solveByElim___lam__2___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LibrarySearch_solveByElim___closed__2 = (const lean_object*)&l_Lean_Meta_LibrarySearch_solveByElim___closed__2_value;
static const lean_array_object l_Lean_Meta_LibrarySearch_solveByElim___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_LibrarySearch_solveByElim___closed__3 = (const lean_object*)&l_Lean_Meta_LibrarySearch_solveByElim___closed__3_value;
static const lean_closure_object l_Lean_Meta_LibrarySearch_solveByElim___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LibrarySearch_grindDischarger___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LibrarySearch_solveByElim___closed__4 = (const lean_object*)&l_Lean_Meta_LibrarySearch_solveByElim___closed__4_value;
static const lean_closure_object l_Lean_Meta_LibrarySearch_solveByElim___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LibrarySearch_tryDischarger___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LibrarySearch_solveByElim___closed__5 = (const lean_object*)&l_Lean_Meta_LibrarySearch_solveByElim___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_solveByElim(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_solveByElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_none_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_none_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_none_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_none_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_mp_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_mp_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_mp_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_mp_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_mpr_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_mpr_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_mpr_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_mpr_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_LibrarySearch_DeclMod_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_ofNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_LibrarySearch_instDecidableEqDeclMod(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_instDecidableEqDeclMod___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_LibrarySearch_instInhabitedDeclMod_default;
LEAN_EXPORT uint8_t l_Lean_Meta_LibrarySearch_instInhabitedDeclMod;
LEAN_EXPORT uint8_t l_Lean_Meta_LibrarySearch_instOrdDeclMod_ord(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_instOrdDeclMod_ord___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_LibrarySearch_instOrdDeclMod___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LibrarySearch_instOrdDeclMod_ord___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LibrarySearch_instOrdDeclMod___closed__0 = (const lean_object*)&l_Lean_Meta_LibrarySearch_instOrdDeclMod___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_LibrarySearch_instOrdDeclMod = (const lean_object*)&l_Lean_Meta_LibrarySearch_instOrdDeclMod___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Meta_LibrarySearch_instHashableDeclMod_hash(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_instHashableDeclMod_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_LibrarySearch_instHashableDeclMod___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LibrarySearch_instHashableDeclMod_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LibrarySearch_instHashableDeclMod___closed__0 = (const lean_object*)&l_Lean_Meta_LibrarySearch_instHashableDeclMod___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_LibrarySearch_instHashableDeclMod = (const lean_object*)&l_Lean_Meta_LibrarySearch_instHashableDeclMod___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Iff"};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 54, 203, 28, 77, 25, 163, 137)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0___closed__1_value),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_858108106____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_858108106____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_ext;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_droppedKeys___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_LibrarySearch_droppedKeys___closed__0 = (const lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__0_value;
static const lean_string_object l_Lean_Meta_LibrarySearch_droppedKeys___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_LibrarySearch_droppedKeys___closed__1 = (const lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__1_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_droppedKeys___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__1_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_LibrarySearch_droppedKeys___closed__2 = (const lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__2_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_droppedKeys___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__2_value),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l_Lean_Meta_LibrarySearch_droppedKeys___closed__3 = (const lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__3_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_droppedKeys___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__0_value)}};
static const lean_object* l_Lean_Meta_LibrarySearch_droppedKeys___closed__4 = (const lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__4_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_droppedKeys___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__4_value)}};
static const lean_object* l_Lean_Meta_LibrarySearch_droppedKeys___closed__5 = (const lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__5_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_droppedKeys___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__3_value),((lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__5_value)}};
static const lean_object* l_Lean_Meta_LibrarySearch_droppedKeys___closed__6 = (const lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__6_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_droppedKeys___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__6_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_LibrarySearch_droppedKeys___closed__7 = (const lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__7_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_droppedKeys___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__0_value),((lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__7_value)}};
static const lean_object* l_Lean_Meta_LibrarySearch_droppedKeys___closed__8 = (const lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__8_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_LibrarySearch_droppedKeys = (const lean_object*)&l_Lean_Meta_LibrarySearch_droppedKeys___closed__8_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_constantsPerImportTask;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_2955776588____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_2955776588____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_starLemmasExt;
static const lean_closure_object l_Lean_Meta_LibrarySearch_libSearchFindDecls___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LibrarySearch_libSearchFindDecls___closed__0 = (const lean_object*)&l_Lean_Meta_LibrarySearch_libSearchFindDecls___closed__0_value;
static lean_once_cell_t l_Lean_Meta_LibrarySearch_libSearchFindDecls___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LibrarySearch_libSearchFindDecls___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_libSearchFindDecls(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_libSearchFindDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LibrarySearch_getStarLemmas___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l_Lean_Meta_LibrarySearch_getStarLemmas___closed__0 = (const lean_object*)&l_Lean_Meta_LibrarySearch_getStarLemmas___closed__0_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_getStarLemmas___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_LibrarySearch_getStarLemmas___closed__0_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_object* l_Lean_Meta_LibrarySearch_getStarLemmas___closed__1 = (const lean_object*)&l_Lean_Meta_LibrarySearch_getStarLemmas___closed__1_value;
static lean_once_cell_t l_Lean_Meta_LibrarySearch_getStarLemmas___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LibrarySearch_getStarLemmas___closed__2;
static const lean_array_object l_Lean_Meta_LibrarySearch_getStarLemmas___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_LibrarySearch_getStarLemmas___closed__3 = (const lean_object*)&l_Lean_Meta_LibrarySearch_getStarLemmas___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_getStarLemmas(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_getStarLemmas___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_mkHeartbeatCheck___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_mkHeartbeatCheck___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_mkHeartbeatCheck___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_mkHeartbeatCheck___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_mkHeartbeatCheck(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_mkHeartbeatCheck___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_interleaveWith___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_interleaveWith___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_interleaveWith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_interleaveWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__0_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "abortSpeculation"};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__0_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__0_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__5_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__7_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__10_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(14, 179, 197, 182, 147, 201, 96, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__0_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(221, 180, 178, 73, 239, 82, 182, 211)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_abortSpeculationId;
static lean_once_cell_t l_Lean_Meta_LibrarySearch_abortSpeculation___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LibrarySearch_abortSpeculation___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_abortSpeculation___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_abortSpeculation(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_LibrarySearch_isAbortSpeculation(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_isAbortSpeculation___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_librarySearchSymm___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_librarySearchSymm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_librarySearchSymm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mp"};
static const lean_object* l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 54, 203, 28, 77, 25, 163, 137)}};
static const lean_ctor_object l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__0___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 220, 216, 40, 239, 165, 44, 174)}};
static const lean_object* l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "mpr"};
static const lean_object* l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 54, 203, 28, 77, 25, 163, 137)}};
static const lean_ctor_object l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(14, 81, 9, 215, 230, 198, 87, 3)}};
static const lean_object* l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___closed__0 = (const lean_object*)&l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___closed__0_value;
static const lean_closure_object l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___closed__1 = (const lean_object*)&l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_isVar(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_isVar___boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "trying "};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__4_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__5_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = " with mp"};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__7_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__8_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " with mpr"};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__10_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__11_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__12_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__2_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__4___boxed(lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LibrarySearch_tryOnEach_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LibrarySearch_tryOnEach_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LibrarySearch_tryOnEach_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LibrarySearch_tryOnEach_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LibrarySearch_tryOnEach_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_LibrarySearch_tryOnEach___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_LibrarySearch_tryOnEach___closed__0 = (const lean_object*)&l_Lean_Meta_LibrarySearch_tryOnEach___closed__0_value;
static const lean_ctor_object l_Lean_Meta_LibrarySearch_tryOnEach___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_LibrarySearch_tryOnEach___closed__0_value)}};
static const lean_object* l_Lean_Meta_LibrarySearch_tryOnEach___closed__1 = (const lean_object*)&l_Lean_Meta_LibrarySearch_tryOnEach___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_tryOnEach(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_tryOnEach___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_abortSpeculation___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_abortSpeculation___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_abortSpeculation___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_abortSpeculation___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__2(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LibrarySearch_libSearchFindDecls___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__4_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__4_spec__4___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 1, 1, 1, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_librarySearch(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_librarySearch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__24_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_57_ = lean_unsigned_to_nat(4259869437u);
v___x_58_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__23_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_));
v___x_59_ = l_Lean_Name_num___override(v___x_58_, v___x_57_);
return v___x_59_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__26_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; 
v___x_61_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__25_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_));
v___x_62_ = lean_obj_once(&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__24_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__24_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__24_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_);
v___x_63_ = l_Lean_Name_str___override(v___x_62_, v___x_61_);
return v___x_63_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__28_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_65_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__27_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_));
v___x_66_ = lean_obj_once(&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__26_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__26_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__26_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_);
v___x_67_ = l_Lean_Name_str___override(v___x_66_, v___x_65_);
return v___x_67_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__29_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_68_ = lean_unsigned_to_nat(2u);
v___x_69_ = lean_obj_once(&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__28_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__28_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__28_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_);
v___x_70_ = l_Lean_Name_num___override(v___x_69_, v___x_68_);
return v___x_70_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_72_; uint8_t v___x_73_; lean_object* v___x_74_; 
v___x_72_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__2_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_));
v___x_73_ = 0;
v___x_74_ = lean_obj_once(&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__29_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__29_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__29_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_72_, v___x_73_, v___x_74_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2____boxed(lean_object* v_a_77_){
_start:
{
lean_object* v_res_78_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_();
v_res_78_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_78_, 0, _res.v0);
}
return v_res_78_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_97_; uint8_t v___x_98_; lean_object* v___x_99_; 
v___x_97_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2_));
v___x_98_ = 0;
v___x_99_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__5_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_97_, v___x_98_, v___x_99_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2____boxed(lean_object* v_a_102_){
_start:
{
lean_object* v_res_103_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2_();
v_res_103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_103_, 0, _res.v0);
}
return v_res_103_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_grindDischarger___lam__0(lean_object* v_x_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_){
_start:
{
lean_object* v___x_112_; uint8_t v_tag_113_; 
v___x_112_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_grindDischarger___lam__0___closed__0));
v_tag_113_ = 0;
struct lean_results_1 _res = {v___x_112_, v_tag_113_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_grindDischarger___lam__0___boxed(lean_object* v_x_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_){
_start:
{
lean_object* v_res_120_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_grindDischarger___lam__0(v_x_114_, v___y_115_, v___y_116_, v___y_117_, v___y_118_);
v_res_120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_120_, 0, _res.v0);
}
lean_dec(v___y_118_);
lean_dec_ref(v___y_117_);
lean_dec(v___y_116_);
lean_dec_ref(v___y_115_);
lean_dec(v_x_114_);
return v_res_120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_grindDischarger(lean_object* v_mvarId_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_){
_start:
{
lean_object* v_a_154_; lean_object* v___y_162_; lean_object* v___y_166_; uint8_t v___y_167_; 
lean_inc(v_mvarId_147_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_147_, v_a_148_, v_a_149_, v_a_150_, v_a_151_);
v___y_166_ = _res.v0;
v___y_167_ = _res.v1;
}
if (v___y_167_ == 0)
{
lean_object* v___y_168_; uint8_t v___y_169_; 
lean_inc(v___y_166_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___y_166_, v_a_148_, v_a_149_, v_a_150_, v_a_151_);
v___y_168_ = _res.v0;
v___y_169_ = _res.v1;
}
if (v___y_169_ == 0)
{
lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___y_177_; uint8_t v___y_178_; 
v___x_170_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_grindDischarger___closed__2));
v___x_171_ = lean_box(0);
v___x_172_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_172_, 0, v___y_168_);
lean_ctor_set(v___x_172_, 1, v___x_171_);
v___x_173_ = l_Lean_Expr_const___override(v___x_170_, v___x_172_);
v___x_174_ = l_Lean_Expr_app___override(v___x_173_, v___y_166_);
v___x_175_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_grindDischarger___closed__3));
v___x_176_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_mvarId_147_, v___x_174_, v___x_175_, v___x_176_, v_a_148_, v_a_149_, v_a_150_, v_a_151_);
v___y_177_ = _res.v0;
v___y_178_ = _res.v1;
}
if (v___y_178_ == 0)
{
if (lean_obj_tag(v___y_177_) == 1)
{
lean_object* v_tail_179_; 
v_tail_179_ = lean_ctor_get(v___y_177_, 1);
if (lean_obj_tag(v_tail_179_) == 0)
{
lean_object* v_head_180_; lean_object* v___x_181_; lean_object* v___y_182_; uint8_t v___y_183_; 
lean_inc(v_tail_179_);
v_head_180_ = lean_ctor_get(v___y_177_, 0);
lean_inc(v_head_180_);
lean_dec_ref_known(v___y_177_, 2);
v___x_181_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_grindDischarger___closed__4));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkDefaultParams(v___x_181_, v_a_148_, v_a_149_, v_a_150_, v_a_151_);
v___y_182_ = _res.v0;
v___y_183_ = _res.v1;
}
if (v___y_183_ == 0)
{
lean_object* v___y_184_; uint8_t v___y_185_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_main(v_head_180_, v___y_182_, v_a_148_, v_a_149_, v_a_150_, v_a_151_);
v___y_184_ = _res.v0;
v___y_185_ = _res.v1;
}
if (v___y_185_ == 0)
{
uint8_t v___x_186_; 
v___x_186_ = l_Lean_Meta_Grind_Result_hasFailed(v___y_184_);
lean_dec(v___y_184_);
if (v___x_186_ == 0)
{
lean_object* v___x_187_; uint8_t v_tag_188_; 
v___x_187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_187_, 0, v_tail_179_);
v_tag_188_ = 0;
struct lean_results_1 _res = {v___x_187_, v_tag_188_};
return _res;
}
else
{
uint8_t v_tag_189_; 
v_tag_189_ = 0;
struct lean_results_1 _res = {v___x_176_, v_tag_189_};
return _res;
}
}
else
{
v_a_154_ = v___y_184_;
goto v___jp_153_;
}
}
else
{
lean_dec(v_head_180_);
v_a_154_ = v___y_182_;
goto v___jp_153_;
}
}
else
{
lean_object* v___x_190_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_grindDischarger___lam__0(v___y_177_, v_a_148_, v_a_149_, v_a_150_, v_a_151_);
v___x_190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_190_, 0, _res.v0);
}
lean_dec_ref_known(v___y_177_, 2);
v___y_162_ = v___x_190_;
goto v___jp_161_;
}
}
else
{
lean_object* v___x_191_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_grindDischarger___lam__0(v___y_177_, v_a_148_, v_a_149_, v_a_150_, v_a_151_);
v___x_191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_191_, 0, _res.v0);
}
lean_dec(v___y_177_);
v___y_162_ = v___x_191_;
goto v___jp_161_;
}
}
else
{
v_a_154_ = v___y_177_;
goto v___jp_153_;
}
}
else
{
lean_dec(v___y_166_);
lean_dec(v_mvarId_147_);
v_a_154_ = v___y_168_;
goto v___jp_153_;
}
}
else
{
lean_dec(v_mvarId_147_);
v_a_154_ = v___y_166_;
goto v___jp_153_;
}
v___jp_153_:
{
uint8_t v___x_155_; 
v___x_155_ = l_Lean_Exception_isInterrupt(v_a_154_);
if (v___x_155_ == 0)
{
uint8_t v___x_156_; 
lean_inc_ref(v_a_154_);
v___x_156_ = l_Lean_Exception_isRuntime(v_a_154_);
if (v___x_156_ == 0)
{
lean_object* v___x_157_; uint8_t v_tag_158_; 
lean_dec_ref(v_a_154_);
v___x_157_ = lean_box(0);
v_tag_158_ = 0;
struct lean_results_1 _res = {v___x_157_, v_tag_158_};
return _res;
}
else
{
uint8_t v_tag_159_; 
v_tag_159_ = 1;
struct lean_results_1 _res = {v_a_154_, v_tag_159_};
return _res;
}
}
else
{
uint8_t v_tag_160_; 
v_tag_160_ = 1;
struct lean_results_1 _res = {v_a_154_, v_tag_160_};
return _res;
}
}
v___jp_161_:
{
lean_object* v_a_163_; lean_object* v_a_164_; uint8_t v_tag_165_; 
v_a_163_ = lean_ctor_get(v___y_162_, 0);
lean_inc(v_a_163_);
lean_dec_ref(v___y_162_);
v_a_164_ = lean_ctor_get(v_a_163_, 0);
lean_inc(v_a_164_);
lean_dec(v_a_163_);
v_tag_165_ = 0;
struct lean_results_1 _res = {v_a_164_, v_tag_165_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_grindDischarger___boxed(lean_object* v_mvarId_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_){
_start:
{
lean_object* v_res_198_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_grindDischarger(v_mvarId_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_);
v_res_198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_198_, 0, _res.v0);
}
lean_dec(v_a_196_);
lean_dec_ref(v_a_195_);
lean_dec(v_a_194_);
lean_dec_ref(v_a_193_);
return v_res_198_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_LibrarySearch_tryDischarger___lam__1(uint8_t v___x_199_, lean_object* v_x_200_){
_start:
{
return v___x_199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___lam__1___boxed(lean_object* v___x_201_, lean_object* v_x_202_){
_start:
{
uint8_t v___x_3494__boxed_203_; uint8_t v_res_204_; lean_object* v_r_205_; 
v___x_3494__boxed_203_ = lean_unbox(v___x_201_);
v_res_204_ = l_Lean_Meta_LibrarySearch_tryDischarger___lam__1(v___x_3494__boxed_203_, v_x_202_);
lean_dec(v_x_202_);
v_r_205_ = lean_box(v_res_204_);
return v_r_205_;
}
}
static lean_object* _init_l_Lean_Meta_LibrarySearch_tryDischarger___closed__11(void){
_start:
{
lean_object* v___x_231_; 
v___x_231_ = l_Array_mkArray0___redArg();
return v___x_231_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_tryDischarger(lean_object* v_mvarId_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_){
_start:
{
lean_object* v_a_249_; lean_object* v___y_257_; lean_object* v___y_261_; uint8_t v___y_262_; 
lean_inc(v_mvarId_242_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_242_, v_a_243_, v_a_244_, v_a_245_, v_a_246_);
v___y_261_ = _res.v0;
v___y_262_ = _res.v1;
}
if (v___y_262_ == 0)
{
lean_object* v___y_263_; uint8_t v___y_264_; 
lean_inc(v___y_261_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___y_261_, v_a_243_, v_a_244_, v_a_245_, v_a_246_);
v___y_263_ = _res.v0;
v___y_264_ = _res.v1;
}
if (v___y_264_ == 0)
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; uint8_t v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___y_273_; uint8_t v___y_274_; 
v___x_265_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_tryDischarger___closed__1));
v___x_266_ = lean_box(0);
v___x_267_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_267_, 0, v___y_263_);
lean_ctor_set(v___x_267_, 1, v___x_266_);
v___x_268_ = l_Lean_Expr_const___override(v___x_265_, v___x_267_);
v___x_269_ = l_Lean_Expr_app___override(v___x_268_, v___y_261_);
v___x_270_ = 0;
v___x_271_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_grindDischarger___closed__3));
v___x_272_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_mvarId_242_, v___x_269_, v___x_271_, v___x_272_, v_a_243_, v_a_244_, v_a_245_, v_a_246_);
v___y_273_ = _res.v0;
v___y_274_ = _res.v1;
}
if (v___y_274_ == 0)
{
if (lean_obj_tag(v___y_273_) == 1)
{
lean_object* v_tail_275_; 
v_tail_275_ = lean_ctor_get(v___y_273_, 1);
if (lean_obj_tag(v_tail_275_) == 0)
{
lean_object* v_head_276_; lean_object* v___x_278_; uint8_t v_isShared_279_; uint8_t v_isSharedCheck_307_; 
lean_inc(v_tail_275_);
v_head_276_ = lean_ctor_get(v___y_273_, 0);
v_isSharedCheck_307_ = !lean_is_exclusive(v___y_273_);
if (v_isSharedCheck_307_ == 0)
{
lean_object* v_unused_308_; 
v_unused_308_ = lean_ctor_get(v___y_273_, 1);
lean_dec(v_unused_308_);
v___x_278_ = v___y_273_;
v_isShared_279_ = v_isSharedCheck_307_;
goto v_resetjp_277_;
}
else
{
lean_inc(v_head_276_);
lean_dec(v___y_273_);
v___x_278_ = lean_box(0);
v_isShared_279_ = v_isSharedCheck_307_;
goto v_resetjp_277_;
}
v_resetjp_277_:
{
lean_object* v_ref_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_285_; 
v_ref_280_ = lean_ctor_get(v_a_245_, 2);
v___x_281_ = l_Lean_SourceInfo_fromRef(v_ref_280_, v___x_270_);
v___x_282_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_tryDischarger___closed__5));
v___x_283_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_tryDischarger___closed__6));
lean_inc(v___x_281_);
if (v_isShared_279_ == 0)
{
lean_ctor_set_tag(v___x_278_, 2);
lean_ctor_set(v___x_278_, 1, v___x_283_);
lean_ctor_set(v___x_278_, 0, v___x_281_);
v___x_285_ = v___x_278_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v___x_281_);
lean_ctor_set(v_reuseFailAlloc_306_, 1, v___x_283_);
v___x_285_ = v_reuseFailAlloc_306_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___y_299_; uint8_t v___y_300_; 
v___x_286_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_tryDischarger___closed__8));
v___x_287_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_tryDischarger___closed__10));
v___x_288_ = lean_obj_once(&l_Lean_Meta_LibrarySearch_tryDischarger___closed__11, &l_Lean_Meta_LibrarySearch_tryDischarger___closed__11_once, _init_l_Lean_Meta_LibrarySearch_tryDischarger___closed__11);
lean_inc_n(v___x_281_, 2);
v___x_289_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_289_, 0, v___x_281_);
lean_ctor_set(v___x_289_, 1, v___x_287_);
lean_ctor_set(v___x_289_, 2, v___x_288_);
v___x_290_ = l_Lean_Syntax_node1(v___x_281_, v___x_286_, v___x_289_);
v___x_291_ = l_Lean_Syntax_node2(v___x_281_, v___x_282_, v___x_285_, v___x_290_);
v___x_292_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_evalTactic___boxed), 10, 1);
lean_closure_set(v___x_292_, 0, v___x_291_);
v___x_293_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_withSuppressedMessages___boxed), 11, 2);
lean_closure_set(v___x_293_, 0, lean_box(0));
lean_closure_set(v___x_293_, 1, v___x_292_);
v___x_294_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_run___boxed), 9, 2);
lean_closure_set(v___x_294_, 0, v_head_276_);
lean_closure_set(v___x_294_, 1, v___x_293_);
v___x_295_ = lean_box(1);
v___x_296_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_tryDischarger___closed__13));
v___x_297_ = l_Lean_Elab_Term_LocalNameIndex_empty;
v___x_298_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_298_, 0, v___x_266_);
lean_ctor_set(v___x_298_, 1, v___x_295_);
lean_ctor_set(v___x_298_, 2, v_tail_275_);
lean_ctor_set(v___x_298_, 3, v___x_266_);
lean_ctor_set(v___x_298_, 4, v___x_266_);
lean_ctor_set(v___x_298_, 5, v___x_295_);
lean_ctor_set(v___x_298_, 6, v___x_266_);
lean_ctor_set(v___x_298_, 7, v___x_295_);
lean_ctor_set(v___x_298_, 8, v___x_297_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_run___redArg(v___x_294_, v___x_296_, v___x_298_, v_a_243_, v_a_244_, v_a_245_, v_a_246_);
v___y_299_ = _res.v0;
v___y_300_ = _res.v1;
}
if (v___y_300_ == 0)
{
lean_object* v_fst_301_; uint8_t v___x_302_; 
v_fst_301_ = lean_ctor_get(v___y_299_, 0);
lean_inc(v_fst_301_);
lean_dec(v___y_299_);
v___x_302_ = l_List_isEmpty___redArg(v_fst_301_);
lean_dec(v_fst_301_);
if (v___x_302_ == 0)
{
uint8_t v_tag_303_; 
v_tag_303_ = 0;
struct lean_results_1 _res = {v___x_272_, v_tag_303_};
return _res;
}
else
{
lean_object* v___x_304_; uint8_t v_tag_305_; 
v___x_304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_304_, 0, v_tail_275_);
v_tag_305_ = 0;
struct lean_results_1 _res = {v___x_304_, v_tag_305_};
return _res;
}
}
else
{
v_a_249_ = v___y_299_;
goto v___jp_248_;
}
}
}
}
else
{
lean_object* v___x_309_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_grindDischarger___lam__0(v___y_273_, v_a_243_, v_a_244_, v_a_245_, v_a_246_);
v___x_309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_309_, 0, _res.v0);
}
lean_dec_ref_known(v___y_273_, 2);
v___y_257_ = v___x_309_;
goto v___jp_256_;
}
}
else
{
lean_object* v___x_310_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_grindDischarger___lam__0(v___y_273_, v_a_243_, v_a_244_, v_a_245_, v_a_246_);
v___x_310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_310_, 0, _res.v0);
}
lean_dec(v___y_273_);
v___y_257_ = v___x_310_;
goto v___jp_256_;
}
}
else
{
v_a_249_ = v___y_273_;
goto v___jp_248_;
}
}
else
{
lean_dec(v___y_261_);
lean_dec(v_mvarId_242_);
v_a_249_ = v___y_263_;
goto v___jp_248_;
}
}
else
{
lean_dec(v_mvarId_242_);
v_a_249_ = v___y_261_;
goto v___jp_248_;
}
v___jp_248_:
{
uint8_t v___x_250_; 
v___x_250_ = l_Lean_Exception_isInterrupt(v_a_249_);
if (v___x_250_ == 0)
{
uint8_t v___x_251_; 
lean_inc_ref(v_a_249_);
v___x_251_ = l_Lean_Exception_isRuntime(v_a_249_);
if (v___x_251_ == 0)
{
lean_object* v___x_252_; uint8_t v_tag_253_; 
lean_dec_ref(v_a_249_);
v___x_252_ = lean_box(0);
v_tag_253_ = 0;
struct lean_results_1 _res = {v___x_252_, v_tag_253_};
return _res;
}
else
{
uint8_t v_tag_254_; 
v_tag_254_ = 1;
struct lean_results_1 _res = {v_a_249_, v_tag_254_};
return _res;
}
}
else
{
uint8_t v_tag_255_; 
v_tag_255_ = 1;
struct lean_results_1 _res = {v_a_249_, v_tag_255_};
return _res;
}
}
v___jp_256_:
{
lean_object* v_a_258_; lean_object* v_a_259_; uint8_t v_tag_260_; 
v_a_258_ = lean_ctor_get(v___y_257_, 0);
lean_inc(v_a_258_);
lean_dec_ref(v___y_257_);
v_a_259_ = lean_ctor_get(v_a_258_, 0);
lean_inc(v_a_259_);
lean_dec(v_a_258_);
v_tag_260_ = 0;
struct lean_results_1 _res = {v_a_259_, v_tag_260_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_tryDischarger___boxed(lean_object* v_mvarId_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_){
_start:
{
lean_object* v_res_317_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_tryDischarger(v_mvarId_311_, v_a_312_, v_a_313_, v_a_314_, v_a_315_);
v_res_317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_317_, 0, _res.v0);
}
lean_dec(v_a_315_);
lean_dec_ref(v_a_314_);
lean_dec(v_a_313_);
lean_dec_ref(v_a_312_);
return v_res_317_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_solveByElim___lam__0(lean_object* v_x_318_, lean_object* v_x_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_){
_start:
{
lean_object* v___x_325_; uint8_t v_tag_326_; 
v___x_325_ = lean_box(0);
v_tag_326_ = 0;
struct lean_results_1 _res = {v___x_325_, v_tag_326_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_solveByElim___lam__0___boxed(lean_object* v_x_327_, lean_object* v_x_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_){
_start:
{
lean_object* v_res_334_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_solveByElim___lam__0(v_x_327_, v_x_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_);
v_res_334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_334_, 0, _res.v0);
}
lean_dec(v___y_332_);
lean_dec_ref(v___y_331_);
lean_dec(v___y_330_);
lean_dec_ref(v___y_329_);
lean_dec(v_x_328_);
lean_dec(v_x_327_);
return v_res_334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_solveByElim___lam__1(lean_object* v_x_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
uint8_t v___x_341_; uint8_t v_tag_342_; lean_object* v___x_343_; 
v___x_341_ = 0;
v_tag_342_ = 0;
v___x_343_ = lean_box(v___x_341_);
struct lean_results_1 _res = {v___x_343_, v_tag_342_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_solveByElim___lam__1___boxed(lean_object* v_x_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_){
_start:
{
lean_object* v_res_350_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_solveByElim___lam__1(v_x_344_, v___y_345_, v___y_346_, v___y_347_, v___y_348_);
v_res_350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_350_, 0, _res.v0);
}
lean_dec(v___y_348_);
lean_dec_ref(v___y_347_);
lean_dec(v___y_346_);
lean_dec_ref(v___y_345_);
lean_dec(v_x_344_);
return v_res_350_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0_spec__0(lean_object* v_msgData_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_){
_start:
{
lean_object* v___x_357_; lean_object* v_env_358_; uint8_t v___x_359_; lean_object* v_env_360_; lean_object* v___x_361_; lean_object* v_toCold_362_; lean_object* v_mctx_363_; lean_object* v_lctx_364_; lean_object* v_options_365_; lean_object* v___x_366_; lean_object* v___x_367_; uint8_t v_tag_368_; 
v___x_357_ = lean_st_ref_get(v___y_355_);
v_env_358_ = lean_ctor_get(v___x_357_, 0);
lean_inc_ref(v_env_358_);
lean_dec(v___x_357_);
v___x_359_ = 0;
v_env_360_ = l_Lean_Environment_setRecordingDeps(v_env_358_, v___x_359_);
v___x_361_ = lean_st_ref_get(v___y_353_);
v_toCold_362_ = lean_ctor_get(v___y_354_, 0);
v_mctx_363_ = lean_ctor_get(v___x_361_, 0);
lean_inc_ref(v_mctx_363_);
lean_dec(v___x_361_);
v_lctx_364_ = lean_ctor_get(v___y_352_, 2);
v_options_365_ = lean_ctor_get(v_toCold_362_, 2);
lean_inc_ref(v_options_365_);
lean_inc_ref(v_lctx_364_);
v___x_366_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_366_, 0, v_env_360_);
lean_ctor_set(v___x_366_, 1, v_mctx_363_);
lean_ctor_set(v___x_366_, 2, v_lctx_364_);
lean_ctor_set(v___x_366_, 3, v_options_365_);
v___x_367_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_367_, 0, v___x_366_);
lean_ctor_set(v___x_367_, 1, v_msgData_351_);
v_tag_368_ = 0;
struct lean_results_1 _res = {v___x_367_, v_tag_368_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0_spec__0___boxed(lean_object* v_msgData_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_){
_start:
{
lean_object* v_res_375_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0_spec__0(v_msgData_369_, v___y_370_, v___y_371_, v___y_372_, v___y_373_);
v_res_375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_375_, 0, _res.v0);
}
lean_dec(v___y_373_);
lean_dec_ref(v___y_372_);
lean_dec(v___y_371_);
lean_dec_ref(v___y_370_);
return v_res_375_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0___redArg(lean_object* v_msg_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_){
_start:
{
lean_object* v_ref_382_; lean_object* v___y_383_; uint8_t v___y_384_; lean_object* v___x_385_; uint8_t v_tag_386_; 
v_ref_382_ = lean_ctor_get(v___y_379_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0_spec__0(v_msg_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_);
v___y_383_ = _res.v0;
v___y_384_ = _res.v1;
}
lean_inc(v_ref_382_);
v___x_385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_385_, 0, v_ref_382_);
lean_ctor_set(v___x_385_, 1, v___y_383_);
v_tag_386_ = 1;
struct lean_results_1 _res = {v___x_385_, v_tag_386_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0___redArg___boxed(lean_object* v_msg_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_){
_start:
{
lean_object* v_res_393_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0___redArg(v_msg_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_);
v_res_393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_393_, 0, _res.v0);
}
lean_dec(v___y_391_);
lean_dec_ref(v___y_390_);
lean_dec(v___y_389_);
lean_dec_ref(v___y_388_);
return v_res_393_;
}
}
static lean_object* _init_l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1(void){
_start:
{
lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_395_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__0));
v___x_396_ = l_Lean_stringToMessageData(v___x_395_);
return v___x_396_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_solveByElim___lam__2(lean_object* v_x_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_){
_start:
{
lean_object* v___x_403_; 
v___x_403_ = lean_obj_once(&l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1, &l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1_once, _init_l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1);
return l_Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0___redArg(v___x_403_, v___y_398_, v___y_399_, v___y_400_, v___y_401_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_solveByElim___lam__2___boxed(lean_object* v_x_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_){
_start:
{
lean_object* v_res_412_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_solveByElim___lam__2(v_x_406_, v___y_407_, v___y_408_, v___y_409_, v___y_410_);
v_res_412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_412_, 0, _res.v0);
}
lean_dec(v___y_410_);
lean_dec_ref(v___y_409_);
lean_dec(v___y_408_);
lean_dec_ref(v___y_407_);
lean_dec(v_x_406_);
return v_res_412_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_solveByElim(lean_object* v_required_420_, uint8_t v_exfalso_421_, lean_object* v_goals_422_, lean_object* v_maxDepth_423_, uint8_t v_grind_424_, uint8_t v_try_x3f_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_){
_start:
{
lean_object* v___x_431_; uint8_t v_transparency_432_; lean_object* v___f_433_; lean_object* v___f_434_; lean_object* v___f_435_; uint8_t v___x_436_; lean_object* v___x_437_; uint8_t v___x_438_; lean_object* v___y_440_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; 
v___x_431_ = l_Lean_Meta_Context_config(v_a_426_);
v_transparency_432_ = lean_ctor_get_uint8(v___x_431_, 9);
lean_dec_ref(v___x_431_);
v___f_433_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_solveByElim___closed__0));
v___f_434_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_solveByElim___closed__1));
v___f_435_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_solveByElim___closed__2));
v___x_436_ = 1;
v___x_437_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_437_, 0, v_maxDepth_423_);
lean_ctor_set(v___x_437_, 1, v___f_433_);
lean_ctor_set(v___x_437_, 2, v___f_434_);
lean_ctor_set(v___x_437_, 3, v___f_435_);
lean_ctor_set_uint8(v___x_437_, sizeof(void*)*4, v___x_436_);
v___x_438_ = 0;
v___x_454_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_grindDischarger___closed__3));
v___x_455_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_455_, 0, v___x_437_);
lean_ctor_set(v___x_455_, 1, v___x_454_);
lean_ctor_set_uint8(v___x_455_, sizeof(void*)*2, v_transparency_432_);
lean_ctor_set_uint8(v___x_455_, sizeof(void*)*2 + 1, v___x_436_);
lean_ctor_set_uint8(v___x_455_, sizeof(void*)*2 + 2, v_exfalso_421_);
v___x_456_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v___x_456_, 0, v___x_455_);
lean_ctor_set_uint8(v___x_456_, sizeof(void*)*1, v___x_436_);
lean_ctor_set_uint8(v___x_456_, sizeof(void*)*1 + 1, v___x_436_);
lean_ctor_set_uint8(v___x_456_, sizeof(void*)*1 + 2, v___x_438_);
lean_ctor_set_uint8(v___x_456_, sizeof(void*)*1 + 3, v___x_438_);
if (v_try_x3f_425_ == 0)
{
if (v_grind_424_ == 0)
{
v___y_440_ = v___x_456_;
goto v___jp_439_;
}
else
{
lean_object* v___x_457_; lean_object* v___x_458_; 
v___x_457_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_solveByElim___closed__4));
v___x_458_ = l_Lean_Meta_SolveByElim_SolveByElimConfig_withDischarge(v___x_456_, v___x_457_);
v___y_440_ = v___x_458_;
goto v___jp_439_;
}
}
else
{
lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_459_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_solveByElim___closed__5));
v___x_460_ = l_Lean_Meta_SolveByElim_SolveByElimConfig_withDischarge(v___x_456_, v___x_459_);
v___y_440_ = v___x_460_;
goto v___jp_439_;
}
v___jp_439_:
{
lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___y_443_; uint8_t v___y_444_; 
v___x_441_ = lean_box(0);
v___x_442_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_solveByElim___closed__3));
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_mkAssumptionSet(v___x_438_, v___x_438_, v___x_441_, v___x_441_, v___x_442_, v_a_426_, v_a_427_, v_a_428_, v_a_429_);
v___y_443_ = _res.v0;
v___y_444_ = _res.v1;
}
if (v___y_444_ == 0)
{
lean_object* v_fst_445_; lean_object* v_snd_446_; uint8_t v___x_447_; 
v_fst_445_ = lean_ctor_get(v___y_443_, 0);
lean_inc(v_fst_445_);
v_snd_446_ = lean_ctor_get(v___y_443_, 1);
lean_inc(v_snd_446_);
lean_dec(v___y_443_);
v___x_447_ = l_List_isEmpty___redArg(v_required_420_);
if (v___x_447_ == 0)
{
lean_object* v___x_448_; 
v___x_448_ = l_Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll(v___y_440_, v_required_420_);
return l_Lean_Meta_SolveByElim_solveByElim(v___x_448_, v_fst_445_, v_snd_446_, v_goals_422_, v_a_426_, v_a_427_, v_a_428_, v_a_429_);
}
else
{
lean_dec(v_required_420_);
return l_Lean_Meta_SolveByElim_solveByElim(v___y_440_, v_fst_445_, v_snd_446_, v_goals_422_, v_a_426_, v_a_427_, v_a_428_, v_a_429_);
}
}
else
{
uint8_t v_tag_453_; 
lean_dec_ref(v___y_440_);
lean_dec(v_goals_422_);
lean_dec(v_required_420_);
v_tag_453_ = 1;
struct lean_results_1 _res = {v___y_443_, v_tag_453_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_solveByElim___boxed(lean_object* v_required_461_, lean_object* v_exfalso_462_, lean_object* v_goals_463_, lean_object* v_maxDepth_464_, lean_object* v_grind_465_, lean_object* v_try_x3f_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_){
_start:
{
uint8_t v_exfalso_boxed_472_; uint8_t v_grind_boxed_473_; uint8_t v_try_x3f_boxed_474_; lean_object* v_res_475_; 
v_exfalso_boxed_472_ = lean_unbox(v_exfalso_462_);
v_grind_boxed_473_ = lean_unbox(v_grind_465_);
v_try_x3f_boxed_474_ = lean_unbox(v_try_x3f_466_);
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_solveByElim(v_required_461_, v_exfalso_boxed_472_, v_goals_463_, v_maxDepth_464_, v_grind_boxed_473_, v_try_x3f_boxed_474_, v_a_467_, v_a_468_, v_a_469_, v_a_470_);
v_res_475_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_475_, 0, _res.v0);
}
lean_dec(v_a_470_);
lean_dec_ref(v_a_469_);
lean_dec(v_a_468_);
lean_dec_ref(v_a_467_);
return v_res_475_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0(lean_object* v_00_u03b1_476_, lean_object* v_msg_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0___redArg(v_msg_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0___boxed(lean_object* v_00_u03b1_485_, lean_object* v_msg_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_){
_start:
{
lean_object* v_res_492_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0(v_00_u03b1_485_, v_msg_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_);
v_res_492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_492_, 0, _res.v0);
}
lean_dec(v___y_490_);
lean_dec_ref(v___y_489_);
lean_dec(v___y_488_);
lean_dec_ref(v___y_487_);
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_ctorIdx___impl(uint8_t v_x_493_){
_start:
{
lean_object* v___x_494_; lean_object* v___x_495_; 
v___x_494_ = lean_box(v_x_493_);
v___x_495_ = lean_obj_tag_nat(v___x_494_);
lean_dec(v___x_494_);
return v___x_495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_ctorIdx___impl___boxed(lean_object* v_x_496_){
_start:
{
uint8_t v_x_4__boxed_497_; lean_object* v_res_498_; 
v_x_4__boxed_497_ = lean_unbox(v_x_496_);
v_res_498_ = l_Lean_Meta_LibrarySearch_DeclMod_ctorIdx___impl(v_x_4__boxed_497_);
return v_res_498_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_ctorElim___redArg(lean_object* v_k_499_){
_start:
{
lean_inc(v_k_499_);
return v_k_499_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_ctorElim___redArg___boxed(lean_object* v_k_500_){
_start:
{
lean_object* v_res_501_; 
v_res_501_ = l_Lean_Meta_LibrarySearch_DeclMod_ctorElim___redArg(v_k_500_);
lean_dec(v_k_500_);
return v_res_501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_ctorElim(lean_object* v_motive_502_, lean_object* v_ctorIdx_503_, uint8_t v_t_504_, lean_object* v_h_505_, lean_object* v_k_506_){
_start:
{
lean_inc(v_k_506_);
return v_k_506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_ctorElim___boxed(lean_object* v_motive_507_, lean_object* v_ctorIdx_508_, lean_object* v_t_509_, lean_object* v_h_510_, lean_object* v_k_511_){
_start:
{
uint8_t v_t_boxed_512_; lean_object* v_res_513_; 
v_t_boxed_512_ = lean_unbox(v_t_509_);
v_res_513_ = l_Lean_Meta_LibrarySearch_DeclMod_ctorElim(v_motive_507_, v_ctorIdx_508_, v_t_boxed_512_, v_h_510_, v_k_511_);
lean_dec(v_k_511_);
lean_dec(v_ctorIdx_508_);
return v_res_513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_none_elim___redArg(lean_object* v_none_514_){
_start:
{
lean_inc(v_none_514_);
return v_none_514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_none_elim___redArg___boxed(lean_object* v_none_515_){
_start:
{
lean_object* v_res_516_; 
v_res_516_ = l_Lean_Meta_LibrarySearch_DeclMod_none_elim___redArg(v_none_515_);
lean_dec(v_none_515_);
return v_res_516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_none_elim(lean_object* v_motive_517_, uint8_t v_t_518_, lean_object* v_h_519_, lean_object* v_none_520_){
_start:
{
lean_inc(v_none_520_);
return v_none_520_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_none_elim___boxed(lean_object* v_motive_521_, lean_object* v_t_522_, lean_object* v_h_523_, lean_object* v_none_524_){
_start:
{
uint8_t v_t_boxed_525_; lean_object* v_res_526_; 
v_t_boxed_525_ = lean_unbox(v_t_522_);
v_res_526_ = l_Lean_Meta_LibrarySearch_DeclMod_none_elim(v_motive_521_, v_t_boxed_525_, v_h_523_, v_none_524_);
lean_dec(v_none_524_);
return v_res_526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_mp_elim___redArg(lean_object* v_mp_527_){
_start:
{
lean_inc(v_mp_527_);
return v_mp_527_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_mp_elim___redArg___boxed(lean_object* v_mp_528_){
_start:
{
lean_object* v_res_529_; 
v_res_529_ = l_Lean_Meta_LibrarySearch_DeclMod_mp_elim___redArg(v_mp_528_);
lean_dec(v_mp_528_);
return v_res_529_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_mp_elim(lean_object* v_motive_530_, uint8_t v_t_531_, lean_object* v_h_532_, lean_object* v_mp_533_){
_start:
{
lean_inc(v_mp_533_);
return v_mp_533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_mp_elim___boxed(lean_object* v_motive_534_, lean_object* v_t_535_, lean_object* v_h_536_, lean_object* v_mp_537_){
_start:
{
uint8_t v_t_boxed_538_; lean_object* v_res_539_; 
v_t_boxed_538_ = lean_unbox(v_t_535_);
v_res_539_ = l_Lean_Meta_LibrarySearch_DeclMod_mp_elim(v_motive_534_, v_t_boxed_538_, v_h_536_, v_mp_537_);
lean_dec(v_mp_537_);
return v_res_539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_mpr_elim___redArg(lean_object* v_mpr_540_){
_start:
{
lean_inc(v_mpr_540_);
return v_mpr_540_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_mpr_elim___redArg___boxed(lean_object* v_mpr_541_){
_start:
{
lean_object* v_res_542_; 
v_res_542_ = l_Lean_Meta_LibrarySearch_DeclMod_mpr_elim___redArg(v_mpr_541_);
lean_dec(v_mpr_541_);
return v_res_542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_mpr_elim(lean_object* v_motive_543_, uint8_t v_t_544_, lean_object* v_h_545_, lean_object* v_mpr_546_){
_start:
{
lean_inc(v_mpr_546_);
return v_mpr_546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_mpr_elim___boxed(lean_object* v_motive_547_, lean_object* v_t_548_, lean_object* v_h_549_, lean_object* v_mpr_550_){
_start:
{
uint8_t v_t_boxed_551_; lean_object* v_res_552_; 
v_t_boxed_551_ = lean_unbox(v_t_548_);
v_res_552_ = l_Lean_Meta_LibrarySearch_DeclMod_mpr_elim(v_motive_547_, v_t_boxed_551_, v_h_549_, v_mpr_550_);
lean_dec(v_mpr_550_);
return v_res_552_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_LibrarySearch_DeclMod_ofNat(lean_object* v_n_553_){
_start:
{
lean_object* v___x_554_; uint8_t v___x_555_; 
v___x_554_ = lean_unsigned_to_nat(0u);
v___x_555_ = lean_nat_dec_le(v_n_553_, v___x_554_);
if (v___x_555_ == 0)
{
lean_object* v___x_556_; uint8_t v___x_557_; 
v___x_556_ = lean_unsigned_to_nat(1u);
v___x_557_ = lean_nat_dec_le(v_n_553_, v___x_556_);
if (v___x_557_ == 0)
{
uint8_t v___x_558_; 
v___x_558_ = 2;
return v___x_558_;
}
else
{
uint8_t v___x_559_; 
v___x_559_ = 1;
return v___x_559_;
}
}
else
{
uint8_t v___x_560_; 
v___x_560_ = 0;
return v___x_560_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_DeclMod_ofNat___boxed(lean_object* v_n_561_){
_start:
{
uint8_t v_res_562_; lean_object* v_r_563_; 
v_res_562_ = l_Lean_Meta_LibrarySearch_DeclMod_ofNat(v_n_561_);
lean_dec(v_n_561_);
v_r_563_ = lean_box(v_res_562_);
return v_r_563_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_LibrarySearch_instDecidableEqDeclMod(uint8_t v_x_564_, uint8_t v_y_565_){
_start:
{
lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; uint8_t v___x_570_; 
v___x_566_ = lean_box(v_x_564_);
v___x_567_ = lean_obj_tag_nat(v___x_566_);
lean_dec(v___x_566_);
v___x_568_ = lean_box(v_y_565_);
v___x_569_ = lean_obj_tag_nat(v___x_568_);
lean_dec(v___x_568_);
v___x_570_ = lean_nat_dec_eq(v___x_567_, v___x_569_);
return v___x_570_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_instDecidableEqDeclMod___boxed(lean_object* v_x_571_, lean_object* v_y_572_){
_start:
{
uint8_t v_x_23__boxed_573_; uint8_t v_y_24__boxed_574_; uint8_t v_res_575_; lean_object* v_r_576_; 
v_x_23__boxed_573_ = lean_unbox(v_x_571_);
v_y_24__boxed_574_ = lean_unbox(v_y_572_);
v_res_575_ = l_Lean_Meta_LibrarySearch_instDecidableEqDeclMod(v_x_23__boxed_573_, v_y_24__boxed_574_);
v_r_576_ = lean_box(v_res_575_);
return v_r_576_;
}
}
static uint8_t _init_l_Lean_Meta_LibrarySearch_instInhabitedDeclMod_default(void){
_start:
{
uint8_t v___x_577_; 
v___x_577_ = 0;
return v___x_577_;
}
}
static uint8_t _init_l_Lean_Meta_LibrarySearch_instInhabitedDeclMod(void){
_start:
{
uint8_t v___x_578_; 
v___x_578_ = 0;
return v___x_578_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_LibrarySearch_instOrdDeclMod_ord(uint8_t v_x_579_, uint8_t v_y_580_){
_start:
{
lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; uint8_t v___x_585_; 
v___x_581_ = lean_box(v_x_579_);
v___x_582_ = lean_obj_tag_nat(v___x_581_);
lean_dec(v___x_581_);
v___x_583_ = lean_box(v_y_580_);
v___x_584_ = lean_obj_tag_nat(v___x_583_);
lean_dec(v___x_583_);
v___x_585_ = lean_nat_dec_lt(v___x_582_, v___x_584_);
if (v___x_585_ == 0)
{
uint8_t v___x_586_; 
v___x_586_ = lean_nat_dec_eq(v___x_582_, v___x_584_);
if (v___x_586_ == 0)
{
uint8_t v___x_587_; 
v___x_587_ = 2;
return v___x_587_;
}
else
{
uint8_t v___x_588_; 
v___x_588_ = 1;
return v___x_588_;
}
}
else
{
uint8_t v___x_589_; 
v___x_589_ = 0;
return v___x_589_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_instOrdDeclMod_ord___boxed(lean_object* v_x_590_, lean_object* v_y_591_){
_start:
{
uint8_t v_x_33__boxed_592_; uint8_t v_y_34__boxed_593_; uint8_t v_res_594_; lean_object* v_r_595_; 
v_x_33__boxed_592_ = lean_unbox(v_x_590_);
v_y_34__boxed_593_ = lean_unbox(v_y_591_);
v_res_594_ = l_Lean_Meta_LibrarySearch_instOrdDeclMod_ord(v_x_33__boxed_592_, v_y_34__boxed_593_);
v_r_595_ = lean_box(v_res_594_);
return v_r_595_;
}
}
LEAN_EXPORT uint64_t l_Lean_Meta_LibrarySearch_instHashableDeclMod_hash(uint8_t v_t_598_){
_start:
{
switch(v_t_598_)
{
case 0:
{
uint64_t v___x_599_; 
v___x_599_ = 0ULL;
return v___x_599_;
}
case 1:
{
uint64_t v___x_600_; 
v___x_600_ = 1ULL;
return v___x_600_;
}
case 2:
{
uint64_t v___x_601_; 
v___x_601_ = 2ULL;
return v___x_601_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_instHashableDeclMod_hash___boxed(lean_object* v_t_602_){
_start:
{
uint8_t v_t_boxed_603_; uint64_t v_res_604_; lean_object* v_r_605_; 
v_t_boxed_603_ = lean_unbox(v_t_602_);
v_res_604_ = l_Lean_Meta_LibrarySearch_instHashableDeclMod_hash(v_t_boxed_603_);
v_r_605_ = lean_box_uint64(v_res_604_);
return v_r_605_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0___redArg___lam__0(lean_object* v_k_608_, lean_object* v_b_609_, lean_object* v_c_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_){
_start:
{
lean_object* v___x_616_; 
lean_inc(v___y_614_);
lean_inc_ref(v___y_613_);
lean_inc(v___y_612_);
lean_inc_ref(v___y_611_);
v___x_616_ = lean_apply_7(v_k_608_, v_b_609_, v_c_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_616_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_616_);
lean_dec_ref(v___x_616_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0___redArg___lam__0___boxed(lean_object* v_k_617_, lean_object* v_b_618_, lean_object* v_c_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_){
_start:
{
lean_object* v_res_625_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0___redArg___lam__0(v_k_617_, v_b_618_, v_c_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_);
v_res_625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_625_, 0, _res.v0);
}
lean_dec(v___y_623_);
lean_dec_ref(v___y_622_);
lean_dec(v___y_621_);
lean_dec_ref(v___y_620_);
return v_res_625_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0___redArg(lean_object* v_type_626_, lean_object* v_k_627_, uint8_t v_cleanupAnnotations_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_){
_start:
{
lean_object* v___f_634_; uint8_t v___x_635_; lean_object* v___x_636_; lean_object* v___y_637_; uint8_t v___y_638_; 
v___f_634_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_634_, 0, v_k_627_);
v___x_635_ = 0;
v___x_636_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_635_, v___x_636_, v_type_626_, v___f_634_, v_cleanupAnnotations_628_, v___x_635_, v___y_629_, v___y_630_, v___y_631_, v___y_632_);
v___y_637_ = _res.v0;
v___y_638_ = _res.v1;
}
if (v___y_638_ == 0)
{
uint8_t v_tag_639_; 
v_tag_639_ = 0;
struct lean_results_1 _res = {v___y_637_, v_tag_639_};
return _res;
}
else
{
uint8_t v_tag_640_; 
v_tag_640_ = 1;
struct lean_results_1 _res = {v___y_637_, v_tag_640_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0___redArg___boxed(lean_object* v_type_641_, lean_object* v_k_642_, lean_object* v_cleanupAnnotations_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_649_; lean_object* v_res_650_; 
v_cleanupAnnotations_boxed_649_ = lean_unbox(v_cleanupAnnotations_643_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0___redArg(v_type_641_, v_k_642_, v_cleanupAnnotations_boxed_649_, v___y_644_, v___y_645_, v___y_646_, v___y_647_);
v_res_650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_650_, 0, _res.v0);
}
lean_dec(v___y_647_);
lean_dec_ref(v___y_646_);
lean_dec(v___y_645_);
lean_dec_ref(v___y_644_);
return v_res_650_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0(lean_object* v_00_u03b1_651_, lean_object* v_type_652_, lean_object* v_k_653_, uint8_t v_cleanupAnnotations_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0___redArg(v_type_652_, v_k_653_, v_cleanupAnnotations_654_, v___y_655_, v___y_656_, v___y_657_, v___y_658_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0___boxed(lean_object* v_00_u03b1_662_, lean_object* v_type_663_, lean_object* v_k_664_, lean_object* v_cleanupAnnotations_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_671_; lean_object* v_res_672_; 
v_cleanupAnnotations_boxed_671_ = lean_unbox(v_cleanupAnnotations_665_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0(v_00_u03b1_662_, v_type_663_, v_k_664_, v_cleanupAnnotations_boxed_671_, v___y_666_, v___y_667_, v___y_668_, v___y_669_);
v_res_672_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_672_, 0, _res.v0);
}
lean_dec(v___y_669_);
lean_dec_ref(v___y_668_);
lean_dec(v___y_667_);
lean_dec_ref(v___y_666_);
return v_res_672_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0(lean_object* v_name_679_, lean_object* v_x_680_, lean_object* v_type_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_){
_start:
{
uint8_t v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___y_690_; uint8_t v___y_691_; 
v___x_687_ = 0;
v___x_688_ = lean_box(v___x_687_);
lean_inc(v_name_679_);
v___x_689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_689_, 0, v_name_679_);
lean_ctor_set(v___x_689_, 1, v___x_688_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(v_type_681_, v___x_689_, v___y_682_, v___y_683_, v___y_684_, v___y_685_);
v___y_690_ = _res.v0;
v___y_691_ = _res.v1;
}
if (v___y_691_ == 0)
{
lean_object* v_key_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; uint8_t v___x_697_; 
v_key_692_ = lean_ctor_get(v___y_690_, 0);
v___x_693_ = lean_unsigned_to_nat(1u);
v___x_694_ = lean_mk_empty_array_with_capacity(v___x_693_);
lean_inc(v___y_690_);
v___x_695_ = lean_array_push(v___x_694_, v___y_690_);
v___x_696_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0___closed__2));
v___x_697_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_key_692_, v___x_696_);
if (v___x_697_ == 0)
{
uint8_t v_tag_698_; 
lean_dec(v___y_690_);
lean_dec(v_name_679_);
v_tag_698_ = 0;
struct lean_results_1 _res = {v___x_695_, v_tag_698_};
return _res;
}
else
{
lean_object* v___x_699_; uint8_t v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___y_703_; uint8_t v___y_704_; 
v___x_699_ = lean_unsigned_to_nat(0u);
v___x_700_ = 1;
v___x_701_ = lean_box(v___x_700_);
lean_inc(v_name_679_);
v___x_702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_702_, 0, v_name_679_);
lean_ctor_set(v___x_702_, 1, v___x_701_);
lean_inc(v___y_690_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg(v___y_690_, v___x_699_, v___x_702_, v___y_682_, v___y_683_, v___y_684_, v___y_685_);
v___y_703_ = _res.v0;
v___y_704_ = _res.v1;
}
if (v___y_704_ == 0)
{
lean_object* v___x_705_; uint8_t v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___y_709_; uint8_t v___y_710_; 
v___x_705_ = lean_array_push(v___x_695_, v___y_703_);
v___x_706_ = 2;
v___x_707_ = lean_box(v___x_706_);
v___x_708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_708_, 0, v_name_679_);
lean_ctor_set(v___x_708_, 1, v___x_707_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg(v___y_690_, v___x_693_, v___x_708_, v___y_682_, v___y_683_, v___y_684_, v___y_685_);
v___y_709_ = _res.v0;
v___y_710_ = _res.v1;
}
if (v___y_710_ == 0)
{
lean_object* v___x_711_; uint8_t v_tag_712_; 
v___x_711_ = lean_array_push(v___x_705_, v___y_709_);
v_tag_712_ = 0;
struct lean_results_1 _res = {v___x_711_, v_tag_712_};
return _res;
}
else
{
uint8_t v_tag_713_; 
lean_dec_ref(v___x_705_);
v_tag_713_ = 1;
struct lean_results_1 _res = {v___y_709_, v_tag_713_};
return _res;
}
}
else
{
uint8_t v_tag_714_; 
lean_dec_ref(v___x_695_);
lean_dec(v___y_690_);
lean_dec(v_name_679_);
v_tag_714_ = 1;
struct lean_results_1 _res = {v___y_703_, v_tag_714_};
return _res;
}
}
}
else
{
uint8_t v_tag_715_; 
lean_dec(v_name_679_);
v_tag_715_ = 1;
struct lean_results_1 _res = {v___y_690_, v_tag_715_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0___boxed(lean_object* v_name_716_, lean_object* v_x_717_, lean_object* v_type_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_){
_start:
{
lean_object* v_res_724_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0(v_name_716_, v_x_717_, v_type_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_);
v_res_724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_724_, 0, _res.v0);
}
lean_dec(v___y_722_);
lean_dec_ref(v___y_721_);
lean_dec(v___y_720_);
lean_dec_ref(v___y_719_);
lean_dec_ref(v_x_717_);
return v_res_724_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport(lean_object* v_name_727_, lean_object* v_c_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_){
_start:
{
lean_object* v___f_734_; lean_object* v___x_735_; lean_object* v_env_736_; uint8_t v___x_737_; 
lean_inc_n(v_name_727_, 2);
v___f_734_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___lam__0___boxed), 8, 1);
lean_closure_set(v___f_734_, 0, v_name_727_);
v___x_735_ = lean_st_ref_get(v_a_732_);
v_env_736_ = lean_ctor_get(v___x_735_, 0);
lean_inc_ref(v_env_736_);
lean_dec(v___x_735_);
v___x_737_ = l_Lean_Linter_isDeprecated(v_env_736_, v_name_727_);
lean_dec_ref(v_env_736_);
if (v___x_737_ == 0)
{
uint8_t v___x_738_; 
v___x_738_ = l_Lean_Name_isMetaprogramming(v_name_727_);
if (v___x_738_ == 0)
{
lean_object* v___x_739_; lean_object* v_type_740_; 
v___x_739_ = l_Lean_AsyncConstantInfo_toConstantVal(v_c_728_);
v_type_740_ = lean_ctor_get(v___x_739_, 2);
lean_inc_ref(v_type_740_);
lean_dec_ref(v___x_739_);
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport_spec__0___redArg(v_type_740_, v___f_734_, v___x_738_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
}
else
{
lean_object* v___x_743_; uint8_t v_tag_744_; 
lean_dec_ref(v___f_734_);
lean_dec_ref(v_c_728_);
v___x_743_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___closed__0));
v_tag_744_ = 0;
struct lean_results_1 _res = {v___x_743_, v_tag_744_};
return _res;
}
}
else
{
lean_object* v___x_745_; uint8_t v_tag_746_; 
lean_dec_ref(v___f_734_);
lean_dec_ref(v_c_728_);
lean_dec(v_name_727_);
v___x_745_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___closed__0));
v_tag_746_ = 0;
struct lean_results_1 _res = {v___x_745_, v_tag_746_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport___boxed(lean_object* v_name_747_, lean_object* v_c_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_){
_start:
{
lean_object* v_res_754_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_addImport(v_name_747_, v_c_748_, v_a_749_, v_a_750_, v_a_751_, v_a_752_);
v_res_754_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_754_, 0, _res.v0);
}
lean_dec(v_a_752_);
lean_dec_ref(v_a_751_);
lean_dec(v_a_750_);
lean_dec_ref(v_a_749_);
return v_res_754_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_858108106____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_756_; lean_object* v___x_757_; uint8_t v_tag_758_; 
v___x_756_ = lean_box(0);
v___x_757_ = lean_st_mk_ref(v___x_756_);
v_tag_758_ = 0;
struct lean_results_1 _res = {v___x_757_, v_tag_758_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_858108106____hygCtx___hyg_2____boxed(lean_object* v_a_759_){
_start:
{
lean_object* v_res_760_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_858108106____hygCtx___hyg_2_();
v_res_760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_760_, 0, _res.v0);
}
return v_res_760_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_constantsPerImportTask(void){
_start:
{
lean_object* v___x_786_; 
v___x_786_ = lean_unsigned_to_nat(6500u);
return v___x_786_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_2955776588____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_788_; lean_object* v___x_789_; uint8_t v_tag_790_; 
v___x_788_ = lean_box(0);
v___x_789_ = lean_st_mk_ref(v___x_788_);
v_tag_790_ = 0;
struct lean_results_1 _res = {v___x_789_, v_tag_790_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_2955776588____hygCtx___hyg_2____boxed(lean_object* v_a_791_){
_start:
{
lean_object* v_res_792_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_2955776588____hygCtx___hyg_2_();
v_res_792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_792_, 0, _res.v0);
}
return v_res_792_;
}
}
static lean_object* _init_l_Lean_Meta_LibrarySearch_libSearchFindDecls___closed__1(void){
_start:
{
lean_object* v_droppedRef_794_; lean_object* v___x_795_; 
v_droppedRef_794_ = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_starLemmasExt;
v___x_795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_795_, 0, v_droppedRef_794_);
return v___x_795_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_libSearchFindDecls(lean_object* v_ty_796_, lean_object* v_a_797_, lean_object* v_a_798_, lean_object* v_a_799_, lean_object* v_a_800_){
_start:
{
lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
v___x_802_ = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_ext;
v___x_803_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_libSearchFindDecls___closed__0));
v___x_804_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_droppedKeys));
v___x_805_ = lean_unsigned_to_nat(6500u);
v___x_806_ = lean_obj_once(&l_Lean_Meta_LibrarySearch_libSearchFindDecls___closed__1, &l_Lean_Meta_LibrarySearch_libSearchFindDecls___closed__1_once, _init_l_Lean_Meta_LibrarySearch_libSearchFindDecls___closed__1);
return l_Lean_Meta_LazyDiscrTree_findMatches___redArg(v___x_802_, v___x_803_, v___x_804_, v___x_805_, v___x_806_, v_ty_796_, v_a_797_, v_a_798_, v_a_799_, v_a_800_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_libSearchFindDecls___boxed(lean_object* v_ty_809_, lean_object* v_a_810_, lean_object* v_a_811_, lean_object* v_a_812_, lean_object* v_a_813_, lean_object* v_a_814_){
_start:
{
lean_object* v_res_815_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_libSearchFindDecls(v_ty_809_, v_a_810_, v_a_811_, v_a_812_, v_a_813_);
v_res_815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_815_, 0, _res.v0);
}
lean_dec(v_a_813_);
lean_dec_ref(v_a_812_);
lean_dec(v_a_811_);
lean_dec_ref(v_a_810_);
return v_res_815_;
}
}
static lean_object* _init_l_Lean_Meta_LibrarySearch_getStarLemmas___closed__2(void){
_start:
{
lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; 
v___x_819_ = lean_box(0);
v___x_820_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_getStarLemmas___closed__1));
v___x_821_ = l_Lean_mkConst(v___x_820_, v___x_819_);
return v___x_821_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_getStarLemmas(lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_){
_start:
{
lean_object* v_ref_829_; lean_object* v___x_830_; 
v_ref_829_ = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_starLemmasExt;
v___x_830_ = lean_st_ref_get(v_ref_829_);
if (!lean_is_scalar(v___x_830_))
{
lean_object* v_val_839_; uint8_t v_tag_840_; 
v_val_839_ = lean_ctor_get(v___x_830_, 0);
lean_inc(v_val_839_);
lean_dec_ref_known(v___x_830_, 1);
v_tag_840_ = 0;
struct lean_results_1 _res = {v_val_839_, v_tag_840_};
return _res;
}
else
{
lean_object* v___x_831_; lean_object* v___y_832_; uint8_t v___y_833_; 
v___x_831_ = lean_obj_once(&l_Lean_Meta_LibrarySearch_getStarLemmas___closed__2, &l_Lean_Meta_LibrarySearch_getStarLemmas___closed__2_once, _init_l_Lean_Meta_LibrarySearch_getStarLemmas___closed__2);
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_libSearchFindDecls(v___x_831_, v_a_824_, v_a_825_, v_a_826_, v_a_827_);
v___y_832_ = _res.v0;
v___y_833_ = _res.v1;
}
if (v___y_833_ == 0)
{
lean_object* v___x_834_; 
lean_dec(v___y_832_);
v___x_834_ = lean_st_ref_get(v_ref_829_);
if (!lean_is_scalar(v___x_834_))
{
lean_object* v_val_837_; uint8_t v_tag_838_; 
v_val_837_ = lean_ctor_get(v___x_834_, 0);
lean_inc(v_val_837_);
lean_dec_ref_known(v___x_834_, 1);
v_tag_838_ = 0;
struct lean_results_1 _res = {v_val_837_, v_tag_838_};
return _res;
}
else
{
lean_object* v___x_835_; uint8_t v_tag_836_; 
v___x_835_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_getStarLemmas___closed__3));
v_tag_836_ = 0;
struct lean_results_1 _res = {v___x_835_, v_tag_836_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_832_, v___y_833_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_getStarLemmas___boxed(lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_){
_start:
{
lean_object* v_res_846_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_getStarLemmas(v_a_841_, v_a_842_, v_a_843_, v_a_844_);
v_res_846_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_846_, 0, _res.v0);
}
lean_dec(v_a_844_);
lean_dec_ref(v_a_843_);
lean_dec(v_a_842_);
lean_dec_ref(v_a_841_);
return v_res_846_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_mkHeartbeatCheck___redArg___lam__0(uint8_t v___x_847_, lean_object* v___x_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_){
_start:
{
if (v___x_847_ == 0)
{
lean_object* v___y_854_; uint8_t v___y_855_; 
{
struct lean_results_1 _res = l_Lean_getRemainingHeartbeats___redArg(v___y_851_);
v___y_854_ = _res.v0;
v___y_855_ = _res.v1;
}
if (v___y_855_ == 0)
{
uint8_t v___x_856_; uint8_t v_tag_857_; lean_object* v___x_858_; 
v___x_856_ = lean_nat_dec_lt(v___y_854_, v___x_848_);
lean_dec(v___y_854_);
v_tag_857_ = 0;
v___x_858_ = lean_box(v___x_856_);
struct lean_results_1 _res = {v___x_858_, v_tag_857_};
return _res;
}
else
{
uint8_t v_tag_859_; 
v_tag_859_ = 1;
struct lean_results_1 _res = {v___y_854_, v_tag_859_};
return _res;
}
}
else
{
uint8_t v___x_860_; uint8_t v_tag_861_; lean_object* v___x_862_; 
v___x_860_ = 0;
v_tag_861_ = 0;
v___x_862_ = lean_box(v___x_860_);
struct lean_results_1 _res = {v___x_862_, v_tag_861_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_mkHeartbeatCheck___redArg___lam__0___boxed(lean_object* v___x_863_, lean_object* v___x_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_){
_start:
{
uint8_t v___x_496__boxed_870_; lean_object* v_res_871_; 
v___x_496__boxed_870_ = lean_unbox(v___x_863_);
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_mkHeartbeatCheck___redArg___lam__0(v___x_496__boxed_870_, v___x_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_);
v_res_871_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_871_, 0, _res.v0);
}
lean_dec(v___y_868_);
lean_dec_ref(v___y_867_);
lean_dec(v___y_866_);
lean_dec_ref(v___y_865_);
lean_dec(v___x_864_);
return v_res_871_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_mkHeartbeatCheck___redArg(lean_object* v_leavePercent_872_, lean_object* v_a_873_){
_start:
{
lean_object* v___y_875_; uint8_t v___y_876_; 
{
struct lean_results_1 _res = l_Lean_getMaxHeartbeats___redArg(v_a_873_);
v___y_875_ = _res.v0;
v___y_876_ = _res.v1;
}
if (v___y_876_ == 0)
{
lean_object* v___y_877_; uint8_t v___y_878_; 
{
struct lean_results_1 _res = l_Lean_getRemainingHeartbeats___redArg(v_a_873_);
v___y_877_ = _res.v0;
v___y_878_ = _res.v1;
}
if (v___y_878_ == 0)
{
lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; uint8_t v___x_883_; lean_object* v___x_884_; lean_object* v___y_885_; uint8_t v_tag_886_; 
v___x_879_ = lean_nat_mul(v___y_877_, v_leavePercent_872_);
lean_dec(v___y_877_);
v___x_880_ = lean_unsigned_to_nat(100u);
v___x_881_ = lean_nat_div(v___x_879_, v___x_880_);
lean_dec(v___x_879_);
v___x_882_ = lean_unsigned_to_nat(0u);
v___x_883_ = lean_nat_dec_eq(v___y_875_, v___x_882_);
lean_dec(v___y_875_);
v___x_884_ = lean_box(v___x_883_);
v___y_885_ = lean_alloc_closure((void*)(l_Lean_Meta_LibrarySearch_mkHeartbeatCheck___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___y_885_, 0, v___x_884_);
lean_closure_set(v___y_885_, 1, v___x_881_);
v_tag_886_ = 0;
struct lean_results_1 _res = {v___y_885_, v_tag_886_};
return _res;
}
else
{
uint8_t v_tag_887_; 
lean_dec(v___y_875_);
v_tag_887_ = 1;
struct lean_results_1 _res = {v___y_877_, v_tag_887_};
return _res;
}
}
else
{
uint8_t v_tag_888_; 
v_tag_888_ = 1;
struct lean_results_1 _res = {v___y_875_, v_tag_888_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_mkHeartbeatCheck___redArg___boxed(lean_object* v_leavePercent_889_, lean_object* v_a_890_, lean_object* v_a_891_){
_start:
{
lean_object* v_res_892_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_mkHeartbeatCheck___redArg(v_leavePercent_889_, v_a_890_);
v_res_892_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_892_, 0, _res.v0);
}
lean_dec_ref(v_a_890_);
lean_dec(v_leavePercent_889_);
return v_res_892_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_mkHeartbeatCheck(lean_object* v_leavePercent_893_, lean_object* v_a_894_, lean_object* v_a_895_, lean_object* v_a_896_, lean_object* v_a_897_){
_start:
{
return l_Lean_Meta_LibrarySearch_mkHeartbeatCheck___redArg(v_leavePercent_893_, v_a_896_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_mkHeartbeatCheck___boxed(lean_object* v_leavePercent_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_){
_start:
{
lean_object* v_res_907_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_mkHeartbeatCheck(v_leavePercent_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
v_res_907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_907_, 0, _res.v0);
}
lean_dec(v_a_905_);
lean_dec_ref(v_a_904_);
lean_dec(v_a_903_);
lean_dec_ref(v_a_902_);
lean_dec(v_leavePercent_901_);
return v_res_907_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__1___redArg(lean_object* v_upperBound_908_, lean_object* v_x_909_, lean_object* v_f_910_, lean_object* v_y_911_, lean_object* v_g_912_, lean_object* v_a_913_, lean_object* v_b_914_){
_start:
{
uint8_t v___x_915_; 
v___x_915_ = lean_nat_dec_lt(v_a_913_, v_upperBound_908_);
if (v___x_915_ == 0)
{
lean_dec(v_a_913_);
lean_dec(v_g_912_);
lean_dec(v_f_910_);
return v_b_914_;
}
else
{
lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; 
v___x_916_ = lean_array_fget_borrowed(v_x_909_, v_a_913_);
lean_inc(v_f_910_);
lean_inc(v___x_916_);
v___x_917_ = lean_apply_1(v_f_910_, v___x_916_);
v___x_918_ = lean_array_push(v_b_914_, v___x_917_);
v___x_919_ = lean_array_fget_borrowed(v_y_911_, v_a_913_);
lean_inc(v_g_912_);
lean_inc(v___x_919_);
v___x_920_ = lean_apply_1(v_g_912_, v___x_919_);
v___x_921_ = lean_array_push(v___x_918_, v___x_920_);
v___x_922_ = lean_unsigned_to_nat(1u);
v___x_923_ = lean_nat_add(v_a_913_, v___x_922_);
lean_dec(v_a_913_);
v_a_913_ = v___x_923_;
v_b_914_ = v___x_921_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__1___redArg___boxed(lean_object* v_upperBound_925_, lean_object* v_x_926_, lean_object* v_f_927_, lean_object* v_y_928_, lean_object* v_g_929_, lean_object* v_a_930_, lean_object* v_b_931_){
_start:
{
lean_object* v_res_932_; 
v_res_932_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__1___redArg(v_upperBound_925_, v_x_926_, v_f_927_, v_y_928_, v_g_929_, v_a_930_, v_b_931_);
lean_dec_ref(v_y_928_);
lean_dec_ref(v_x_926_);
lean_dec(v_upperBound_925_);
return v_res_932_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__0___redArg(lean_object* v_g_933_, size_t v_sz_934_, size_t v_i_935_, lean_object* v_bs_936_){
_start:
{
uint8_t v___x_937_; 
v___x_937_ = lean_usize_dec_lt(v_i_935_, v_sz_934_);
if (v___x_937_ == 0)
{
lean_dec(v_g_933_);
return v_bs_936_;
}
else
{
lean_object* v_v_938_; lean_object* v___x_939_; lean_object* v_bs_x27_940_; lean_object* v___x_941_; size_t v___x_942_; size_t v___x_943_; lean_object* v___x_944_; 
v_v_938_ = lean_array_uget(v_bs_936_, v_i_935_);
v___x_939_ = lean_unsigned_to_nat(0u);
v_bs_x27_940_ = lean_array_uset(v_bs_936_, v_i_935_, v___x_939_);
lean_inc(v_g_933_);
v___x_941_ = lean_apply_1(v_g_933_, v_v_938_);
v___x_942_ = ((size_t)1ULL);
v___x_943_ = lean_usize_add(v_i_935_, v___x_942_);
v___x_944_ = lean_array_uset(v_bs_x27_940_, v_i_935_, v___x_941_);
v_i_935_ = v___x_943_;
v_bs_936_ = v___x_944_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__0___redArg___boxed(lean_object* v_g_946_, lean_object* v_sz_947_, lean_object* v_i_948_, lean_object* v_bs_949_){
_start:
{
size_t v_sz_boxed_950_; size_t v_i_boxed_951_; lean_object* v_res_952_; 
v_sz_boxed_950_ = lean_unbox_usize(v_sz_947_);
lean_dec(v_sz_947_);
v_i_boxed_951_ = lean_unbox_usize(v_i_948_);
lean_dec(v_i_948_);
v_res_952_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__0___redArg(v_g_946_, v_sz_boxed_950_, v_i_boxed_951_, v_bs_949_);
return v_res_952_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_interleaveWith___redArg(lean_object* v_f_953_, lean_object* v_x_954_, lean_object* v_g_955_, lean_object* v_y_956_){
_start:
{
lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v_res_960_; lean_object* v___y_962_; uint8_t v___x_976_; 
v___x_957_ = lean_array_get_size(v_x_954_);
v___x_958_ = lean_array_get_size(v_y_956_);
v___x_959_ = lean_nat_add(v___x_957_, v___x_958_);
v_res_960_ = lean_mk_empty_array_with_capacity(v___x_959_);
lean_dec(v___x_959_);
v___x_976_ = lean_nat_dec_le(v___x_957_, v___x_958_);
if (v___x_976_ == 0)
{
v___y_962_ = v___x_958_;
goto v___jp_961_;
}
else
{
v___y_962_ = v___x_957_;
goto v___jp_961_;
}
v___jp_961_:
{
lean_object* v___x_963_; lean_object* v___x_964_; uint8_t v___x_965_; 
v___x_963_ = lean_unsigned_to_nat(0u);
lean_inc(v_g_955_);
lean_inc(v_f_953_);
v___x_964_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__1___redArg(v___y_962_, v_x_954_, v_f_953_, v_y_956_, v_g_955_, v___x_963_, v_res_960_);
v___x_965_ = lean_nat_dec_lt(v___y_962_, v___x_957_);
if (v___x_965_ == 0)
{
lean_object* v___x_966_; size_t v_sz_967_; size_t v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; 
lean_dec(v_f_953_);
v___x_966_ = l_Array_extract___redArg(v_y_956_, v___y_962_, v___x_958_);
v_sz_967_ = lean_array_size(v___x_966_);
v___x_968_ = ((size_t)0ULL);
v___x_969_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__0___redArg(v_g_955_, v_sz_967_, v___x_968_, v___x_966_);
v___x_970_ = l_Array_append___redArg(v___x_964_, v___x_969_);
lean_dec_ref(v___x_969_);
return v___x_970_;
}
else
{
lean_object* v___x_971_; size_t v_sz_972_; size_t v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; 
lean_dec(v_g_955_);
v___x_971_ = l_Array_extract___redArg(v_x_954_, v___y_962_, v___x_957_);
v_sz_972_ = lean_array_size(v___x_971_);
v___x_973_ = ((size_t)0ULL);
v___x_974_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__0___redArg(v_f_953_, v_sz_972_, v___x_973_, v___x_971_);
v___x_975_ = l_Array_append___redArg(v___x_964_, v___x_974_);
lean_dec_ref(v___x_974_);
return v___x_975_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_interleaveWith___redArg___boxed(lean_object* v_f_977_, lean_object* v_x_978_, lean_object* v_g_979_, lean_object* v_y_980_){
_start:
{
lean_object* v_res_981_; 
v_res_981_ = l_Lean_Meta_LibrarySearch_interleaveWith___redArg(v_f_977_, v_x_978_, v_g_979_, v_y_980_);
lean_dec_ref(v_y_980_);
lean_dec_ref(v_x_978_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_interleaveWith(lean_object* v_00_u03b1_982_, lean_object* v_00_u03b2_983_, lean_object* v_00_u03b3_984_, lean_object* v_f_985_, lean_object* v_x_986_, lean_object* v_g_987_, lean_object* v_y_988_){
_start:
{
lean_object* v___x_989_; 
v___x_989_ = l_Lean_Meta_LibrarySearch_interleaveWith___redArg(v_f_985_, v_x_986_, v_g_987_, v_y_988_);
return v___x_989_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_interleaveWith___boxed(lean_object* v_00_u03b1_990_, lean_object* v_00_u03b2_991_, lean_object* v_00_u03b3_992_, lean_object* v_f_993_, lean_object* v_x_994_, lean_object* v_g_995_, lean_object* v_y_996_){
_start:
{
lean_object* v_res_997_; 
v_res_997_ = l_Lean_Meta_LibrarySearch_interleaveWith(v_00_u03b1_990_, v_00_u03b2_991_, v_00_u03b3_992_, v_f_993_, v_x_994_, v_g_995_, v_y_996_);
lean_dec_ref(v_y_996_);
lean_dec_ref(v_x_994_);
return v_res_997_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__0(lean_object* v_00_u03b2_998_, lean_object* v_00_u03b3_999_, lean_object* v_g_1000_, size_t v_sz_1001_, size_t v_i_1002_, lean_object* v_bs_1003_){
_start:
{
lean_object* v___x_1004_; 
v___x_1004_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__0___redArg(v_g_1000_, v_sz_1001_, v_i_1002_, v_bs_1003_);
return v___x_1004_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__0___boxed(lean_object* v_00_u03b2_1005_, lean_object* v_00_u03b3_1006_, lean_object* v_g_1007_, lean_object* v_sz_1008_, lean_object* v_i_1009_, lean_object* v_bs_1010_){
_start:
{
size_t v_sz_boxed_1011_; size_t v_i_boxed_1012_; lean_object* v_res_1013_; 
v_sz_boxed_1011_ = lean_unbox_usize(v_sz_1008_);
lean_dec(v_sz_1008_);
v_i_boxed_1012_ = lean_unbox_usize(v_i_1009_);
lean_dec(v_i_1009_);
v_res_1013_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__0(v_00_u03b2_1005_, v_00_u03b3_1006_, v_g_1007_, v_sz_boxed_1011_, v_i_boxed_1012_, v_bs_1010_);
return v_res_1013_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__1(lean_object* v_00_u03b3_1014_, lean_object* v_upperBound_1015_, lean_object* v_00_u03b1_1016_, lean_object* v_x_1017_, lean_object* v_f_1018_, lean_object* v_00_u03b2_1019_, lean_object* v_y_1020_, lean_object* v_g_1021_, lean_object* v_inst_1022_, lean_object* v_R_1023_, lean_object* v_a_1024_, lean_object* v_b_1025_, lean_object* v_c_1026_){
_start:
{
lean_object* v___x_1027_; 
v___x_1027_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__1___redArg(v_upperBound_1015_, v_x_1017_, v_f_1018_, v_y_1020_, v_g_1021_, v_a_1024_, v_b_1025_);
return v___x_1027_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__1___boxed(lean_object* v_00_u03b3_1028_, lean_object* v_upperBound_1029_, lean_object* v_00_u03b1_1030_, lean_object* v_x_1031_, lean_object* v_f_1032_, lean_object* v_00_u03b2_1033_, lean_object* v_y_1034_, lean_object* v_g_1035_, lean_object* v_inst_1036_, lean_object* v_R_1037_, lean_object* v_a_1038_, lean_object* v_b_1039_, lean_object* v_c_1040_){
_start:
{
lean_object* v_res_1041_; 
v_res_1041_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LibrarySearch_interleaveWith_spec__1(v_00_u03b3_1028_, v_upperBound_1029_, v_00_u03b1_1030_, v_x_1031_, v_f_1032_, v_00_u03b2_1033_, v_y_1034_, v_g_1035_, v_inst_1036_, v_R_1037_, v_a_1038_, v_b_1039_, v_c_1040_);
lean_dec_ref(v_y_1034_);
lean_dec_ref(v_x_1031_);
lean_dec(v_upperBound_1029_);
return v_res_1041_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1049_; 
v___x_1049_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2_));
return l_Lean_registerInternalExceptionId(v___x_1049_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2____boxed(lean_object* v_a_1052_){
_start:
{
lean_object* v_res_1053_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2_();
v_res_1053_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1053_, 0, _res.v0);
}
return v_res_1053_;
}
}
static lean_object* _init_l_Lean_Meta_LibrarySearch_abortSpeculation___redArg___closed__0(void){
_start:
{
lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; 
v___x_1054_ = lean_box(0);
v___x_1055_ = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_abortSpeculationId;
v___x_1056_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1056_, 0, v___x_1055_);
lean_ctor_set(v___x_1056_, 1, v___x_1054_);
return v___x_1056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_abortSpeculation___redArg(lean_object* v_inst_1057_){
_start:
{
lean_object* v_throw_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; 
v_throw_1058_ = lean_ctor_get(v_inst_1057_, 0);
lean_inc(v_throw_1058_);
lean_dec_ref(v_inst_1057_);
v___x_1059_ = lean_obj_once(&l_Lean_Meta_LibrarySearch_abortSpeculation___redArg___closed__0, &l_Lean_Meta_LibrarySearch_abortSpeculation___redArg___closed__0_once, _init_l_Lean_Meta_LibrarySearch_abortSpeculation___redArg___closed__0);
v___x_1060_ = lean_apply_2(v_throw_1058_, lean_box(0), v___x_1059_);
return v___x_1060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_abortSpeculation(lean_object* v_m_1061_, lean_object* v_00_u03b1_1062_, lean_object* v_inst_1063_){
_start:
{
lean_object* v___x_1064_; 
v___x_1064_ = l_Lean_Meta_LibrarySearch_abortSpeculation___redArg(v_inst_1063_);
return v___x_1064_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_LibrarySearch_isAbortSpeculation(lean_object* v_x_1065_){
_start:
{
if (lean_ptr_tag(v_x_1065_) == 1)
{
lean_object* v_id_1066_; lean_object* v___x_1067_; uint8_t v___x_1068_; 
v_id_1066_ = lean_ctor_get(v_x_1065_, 0);
v___x_1067_ = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_abortSpeculationId;
v___x_1068_ = l_Lean_instBEqInternalExceptionId_beq(v_id_1066_, v___x_1067_);
return v___x_1068_;
}
else
{
uint8_t v___x_1069_; 
v___x_1069_ = 0;
return v___x_1069_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_isAbortSpeculation___boxed(lean_object* v_x_1070_){
_start:
{
uint8_t v_res_1071_; lean_object* v_r_1072_; 
v_res_1071_ = l_Lean_Meta_LibrarySearch_isAbortSpeculation(v_x_1070_);
lean_dec_ref(v_x_1070_);
v_r_1072_ = lean_box(v_res_1071_);
return v_r_1072_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__0___redArg(lean_object* v_x_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_){
_start:
{
lean_object* v___y_1079_; uint8_t v___y_1080_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_1075_, v___y_1077_);
v___y_1079_ = _res.v0;
v___y_1080_ = _res.v1;
}
if (v___y_1080_ == 0)
{
lean_object* v___x_1081_; 
lean_inc(v___y_1077_);
lean_inc_ref(v___y_1076_);
lean_inc(v___y_1075_);
lean_inc_ref(v___y_1074_);
v___x_1081_ = lean_apply_5(v_x_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_, lean_box(0));
if (lean_ptr_tag(v___x_1081_) == 0)
{
lean_object* v_a_1082_; lean_object* v___x_1084_; uint8_t v_isShared_1085_; uint8_t v_isSharedCheck_1090_; 
lean_dec(v___y_1079_);
v_a_1082_ = lean_ctor_get(v___x_1081_, 0);
v_isSharedCheck_1090_ = !lean_is_exclusive(v___x_1081_);
if (v_isSharedCheck_1090_ == 0)
{
v___x_1084_ = v___x_1081_;
v_isShared_1085_ = v_isSharedCheck_1090_;
goto v_resetjp_1083_;
}
else
{
lean_inc(v_a_1082_);
lean_dec(v___x_1081_);
v___x_1084_ = lean_box(0);
v_isShared_1085_ = v_isSharedCheck_1090_;
goto v_resetjp_1083_;
}
v_resetjp_1083_:
{
lean_object* v___x_1087_; 
if (v_isShared_1085_ == 0)
{
lean_ctor_set_tag(v___x_1084_, 1);
v___x_1087_ = v___x_1084_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1089_; 
v_reuseFailAlloc_1089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1089_, 0, v_a_1082_);
v___x_1087_ = v_reuseFailAlloc_1089_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
uint8_t v_tag_1088_; 
v_tag_1088_ = 0;
struct lean_results_1 _res = {v___x_1087_, v_tag_1088_};
return _res;
}
}
}
else
{
lean_object* v_a_1091_; uint8_t v___x_1092_; 
v_a_1091_ = lean_ctor_get(v___x_1081_, 0);
lean_inc(v_a_1091_);
lean_dec_ref_known(v___x_1081_, 1);
v___x_1092_ = l_Lean_Exception_isInterrupt(v_a_1091_);
if (v___x_1092_ == 0)
{
uint8_t v___x_1093_; 
lean_inc(v_a_1091_);
v___x_1093_ = l_Lean_Exception_isRuntime(v_a_1091_);
if (v___x_1093_ == 0)
{
lean_object* v___y_1094_; uint8_t v___y_1095_; 
lean_dec(v_a_1091_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_1079_, v___y_1075_, v___y_1077_);
v___y_1094_ = _res.v0;
v___y_1095_ = _res.v1;
}
if (v___y_1095_ == 0)
{
lean_object* v___x_1096_; uint8_t v_tag_1097_; 
lean_dec(v___y_1094_);
v___x_1096_ = lean_box(0);
v_tag_1097_ = 0;
struct lean_results_1 _res = {v___x_1096_, v_tag_1097_};
return _res;
}
else
{
uint8_t v_tag_1098_; 
v_tag_1098_ = 1;
struct lean_results_1 _res = {v___y_1094_, v_tag_1098_};
return _res;
}
}
else
{
uint8_t v_tag_1099_; 
lean_dec(v___y_1079_);
v_tag_1099_ = 1;
struct lean_results_1 _res = {v_a_1091_, v_tag_1099_};
return _res;
}
}
else
{
uint8_t v_tag_1100_; 
lean_dec(v___y_1079_);
v_tag_1100_ = 1;
struct lean_results_1 _res = {v_a_1091_, v_tag_1100_};
return _res;
}
}
}
else
{
uint8_t v_tag_1101_; 
lean_dec_ref(v_x_1073_);
v_tag_1101_ = 1;
struct lean_results_1 _res = {v___y_1079_, v_tag_1101_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__0___redArg___boxed(lean_object* v_x_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_){
_start:
{
lean_object* v_res_1108_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__0___redArg(v_x_1102_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_);
v_res_1108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1108_, 0, _res.v0);
}
lean_dec(v___y_1106_);
lean_dec_ref(v___y_1105_);
lean_dec(v___y_1104_);
lean_dec_ref(v___y_1103_);
return v_res_1108_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__0(lean_object* v_00_u03b1_1109_, lean_object* v_x_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_){
_start:
{
return l_Lean_observing_x3f___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__0___redArg(v_x_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_);
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__0___boxed(lean_object* v_00_u03b1_1118_, lean_object* v_x_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_){
_start:
{
lean_object* v_res_1125_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__0(v_00_u03b1_1118_, v_x_1119_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_);
v_res_1125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1125_, 0, _res.v0);
}
lean_dec(v___y_1123_);
lean_dec_ref(v___y_1122_);
lean_dec(v___y_1121_);
lean_dec_ref(v___y_1120_);
return v_res_1125_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__1___redArg(lean_object* v_e_1126_, lean_object* v___y_1127_){
_start:
{
uint8_t v___x_1129_; 
v___x_1129_ = l_Lean_Expr_hasMVar(v_e_1126_);
if (v___x_1129_ == 0)
{
uint8_t v_tag_1130_; 
v_tag_1130_ = 0;
struct lean_results_1 _res = {v_e_1126_, v_tag_1130_};
return _res;
}
else
{
lean_object* v___x_1131_; lean_object* v_mctx_1132_; lean_object* v___x_1133_; lean_object* v_fst_1134_; lean_object* v_snd_1135_; lean_object* v___x_1136_; lean_object* v_cache_1137_; lean_object* v_zetaDeltaFVarIds_1138_; lean_object* v_postponed_1139_; lean_object* v_diag_1140_; lean_object* v___x_1142_; uint8_t v_isShared_1143_; uint8_t v_isSharedCheck_1149_; 
v___x_1131_ = lean_st_ref_get(v___y_1127_);
v_mctx_1132_ = lean_ctor_get(v___x_1131_, 0);
lean_inc_ref(v_mctx_1132_);
lean_dec(v___x_1131_);
v___x_1133_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1126_, v_mctx_1132_);
v_fst_1134_ = lean_ctor_get(v___x_1133_, 0);
lean_inc(v_fst_1134_);
v_snd_1135_ = lean_ctor_get(v___x_1133_, 1);
lean_inc(v_snd_1135_);
lean_dec_ref(v___x_1133_);
v___x_1136_ = lean_st_ref_take(v___y_1127_);
v_cache_1137_ = lean_ctor_get(v___x_1136_, 1);
v_zetaDeltaFVarIds_1138_ = lean_ctor_get(v___x_1136_, 2);
v_postponed_1139_ = lean_ctor_get(v___x_1136_, 3);
v_diag_1140_ = lean_ctor_get(v___x_1136_, 4);
v_isSharedCheck_1149_ = !lean_is_exclusive(v___x_1136_);
if (v_isSharedCheck_1149_ == 0)
{
lean_object* v_unused_1150_; 
v_unused_1150_ = lean_ctor_get(v___x_1136_, 0);
lean_dec(v_unused_1150_);
v___x_1142_ = v___x_1136_;
v_isShared_1143_ = v_isSharedCheck_1149_;
goto v_resetjp_1141_;
}
else
{
lean_inc(v_diag_1140_);
lean_inc(v_postponed_1139_);
lean_inc(v_zetaDeltaFVarIds_1138_);
lean_inc(v_cache_1137_);
lean_dec(v___x_1136_);
v___x_1142_ = lean_box(0);
v_isShared_1143_ = v_isSharedCheck_1149_;
goto v_resetjp_1141_;
}
v_resetjp_1141_:
{
lean_object* v___x_1145_; 
if (v_isShared_1143_ == 0)
{
lean_ctor_set(v___x_1142_, 0, v_snd_1135_);
v___x_1145_ = v___x_1142_;
goto v_reusejp_1144_;
}
else
{
lean_object* v_reuseFailAlloc_1148_; 
v_reuseFailAlloc_1148_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1148_, 0, v_snd_1135_);
lean_ctor_set(v_reuseFailAlloc_1148_, 1, v_cache_1137_);
lean_ctor_set(v_reuseFailAlloc_1148_, 2, v_zetaDeltaFVarIds_1138_);
lean_ctor_set(v_reuseFailAlloc_1148_, 3, v_postponed_1139_);
lean_ctor_set(v_reuseFailAlloc_1148_, 4, v_diag_1140_);
v___x_1145_ = v_reuseFailAlloc_1148_;
goto v_reusejp_1144_;
}
v_reusejp_1144_:
{
lean_object* v___x_1146_; uint8_t v_tag_1147_; 
v___x_1146_ = lean_st_ref_put(v___y_1127_, v___x_1145_);
v_tag_1147_ = 0;
struct lean_results_1 _res = {v_fst_1134_, v_tag_1147_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__1___redArg___boxed(lean_object* v_e_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_){
_start:
{
lean_object* v_res_1154_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__1___redArg(v_e_1151_, v___y_1152_);
v_res_1154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1154_, 0, _res.v0);
}
lean_dec(v___y_1152_);
return v_res_1154_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__1(lean_object* v_e_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__1___redArg(v_e_1155_, v___y_1157_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__1___boxed(lean_object* v_e_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_){
_start:
{
lean_object* v_res_1169_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__1(v_e_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_);
v_res_1169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1169_, 0, _res.v0);
}
lean_dec(v___y_1167_);
lean_dec_ref(v___y_1166_);
lean_dec(v___y_1165_);
lean_dec_ref(v___y_1164_);
return v_res_1169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_librarySearchSymm___lam__0(lean_object* v___x_1170_, lean_object* v_x_1171_){
_start:
{
lean_object* v___x_1172_; 
v___x_1172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1170_);
lean_ctor_set(v___x_1172_, 1, v_x_1171_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__2(lean_object* v___x_1173_, size_t v_sz_1174_, size_t v_i_1175_, lean_object* v_bs_1176_){
_start:
{
uint8_t v___x_1177_; 
v___x_1177_ = lean_usize_dec_lt(v_i_1175_, v_sz_1174_);
if (v___x_1177_ == 0)
{
lean_dec_ref(v___x_1173_);
return v_bs_1176_;
}
else
{
lean_object* v_v_1178_; lean_object* v___x_1179_; lean_object* v_bs_x27_1180_; lean_object* v___x_1181_; size_t v___x_1182_; size_t v___x_1183_; lean_object* v___x_1184_; 
v_v_1178_ = lean_array_uget(v_bs_1176_, v_i_1175_);
v___x_1179_ = lean_unsigned_to_nat(0u);
v_bs_x27_1180_ = lean_array_uset(v_bs_1176_, v_i_1175_, v___x_1179_);
lean_inc_ref(v___x_1173_);
v___x_1181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1173_);
lean_ctor_set(v___x_1181_, 1, v_v_1178_);
v___x_1182_ = ((size_t)1ULL);
v___x_1183_ = lean_usize_add(v_i_1175_, v___x_1182_);
v___x_1184_ = lean_array_uset(v_bs_x27_1180_, v_i_1175_, v___x_1181_);
v_i_1175_ = v___x_1183_;
v_bs_1176_ = v___x_1184_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__2___boxed(lean_object* v___x_1186_, lean_object* v_sz_1187_, lean_object* v_i_1188_, lean_object* v_bs_1189_){
_start:
{
size_t v_sz_boxed_1190_; size_t v_i_boxed_1191_; lean_object* v_res_1192_; 
v_sz_boxed_1190_ = lean_unbox_usize(v_sz_1187_);
lean_dec(v_sz_1187_);
v_i_boxed_1191_ = lean_unbox_usize(v_i_1188_);
lean_dec(v_i_1188_);
v_res_1192_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__2(v___x_1186_, v_sz_boxed_1190_, v_i_boxed_1191_, v_bs_1189_);
return v_res_1192_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_librarySearchSymm(lean_object* v_searchFn_1193_, lean_object* v_goal_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_){
_start:
{
lean_object* v___y_1200_; uint8_t v___y_1201_; 
lean_inc(v_goal_1194_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_goal_1194_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_);
v___y_1200_ = _res.v0;
v___y_1201_ = _res.v1;
}
if (v___y_1201_ == 0)
{
lean_object* v___x_1202_; 
lean_inc_ref(v_searchFn_1193_);
lean_inc(v_a_1198_);
lean_inc_ref(v_a_1197_);
lean_inc(v_a_1196_);
lean_inc_ref(v_a_1195_);
v___x_1202_ = lean_apply_6(v_searchFn_1193_, v___y_1200_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_, lean_box(0));
if (lean_ptr_tag(v___x_1202_) == 0)
{
lean_object* v_a_1203_; lean_object* v___x_1204_; lean_object* v_mctx_1205_; lean_object* v___x_1206_; lean_object* v___f_1207_; lean_object* v___x_1208_; lean_object* v___y_1209_; uint8_t v___y_1210_; 
v_a_1203_ = lean_ctor_get(v___x_1202_, 0);
lean_inc(v_a_1203_);
lean_dec_ref_known(v___x_1202_, 1);
v___x_1204_ = lean_st_ref_get(v_a_1196_);
v_mctx_1205_ = lean_ctor_get(v___x_1204_, 0);
lean_inc_ref_n(v_mctx_1205_, 2);
lean_dec(v___x_1204_);
lean_inc(v_goal_1194_);
v___x_1206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1206_, 0, v_goal_1194_);
lean_ctor_set(v___x_1206_, 1, v_mctx_1205_);
lean_inc_ref(v___x_1206_);
v___f_1207_ = lean_alloc_closure((void*)(l_Lean_Meta_LibrarySearch_librarySearchSymm___lam__0), 2, 1);
lean_closure_set(v___f_1207_, 0, v___x_1206_);
v___x_1208_ = lean_alloc_closure((void*)(l_Lean_MVarId_applySymm___boxed), 6, 1);
lean_closure_set(v___x_1208_, 0, v_goal_1194_);
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__0___redArg(v___x_1208_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_);
v___y_1209_ = _res.v0;
v___y_1210_ = _res.v1;
}
if (v___y_1210_ == 0)
{
if (lean_obj_tag(v___y_1209_) == 1)
{
lean_object* v_val_1211_; lean_object* v___y_1212_; uint8_t v___y_1213_; 
lean_dec_ref_known(v___x_1206_, 2);
v_val_1211_ = lean_ctor_get(v___y_1209_, 0);
lean_inc_n(v_val_1211_, 2);
lean_dec_ref_known(v___y_1209_, 1);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_val_1211_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_);
v___y_1212_ = _res.v0;
v___y_1213_ = _res.v1;
}
if (v___y_1213_ == 0)
{
lean_object* v___y_1214_; uint8_t v___y_1215_; lean_object* v___x_1216_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__1___redArg(v___y_1212_, v_a_1196_);
v___y_1214_ = _res.v0;
v___y_1215_ = _res.v1;
}
lean_inc(v_a_1198_);
lean_inc_ref(v_a_1197_);
lean_inc(v_a_1196_);
lean_inc_ref(v_a_1195_);
v___x_1216_ = lean_apply_6(v_searchFn_1193_, v___y_1214_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_, lean_box(0));
if (lean_ptr_tag(v___x_1216_) == 0)
{
lean_object* v_a_1217_; lean_object* v___x_1218_; lean_object* v_mctx_1219_; lean_object* v___x_1220_; lean_object* v___f_1221_; lean_object* v___x_1222_; lean_object* v_cache_1223_; lean_object* v_zetaDeltaFVarIds_1224_; lean_object* v_postponed_1225_; lean_object* v_diag_1226_; lean_object* v___x_1228_; uint8_t v_isShared_1229_; uint8_t v_isSharedCheck_1236_; 
v_a_1217_ = lean_ctor_get(v___x_1216_, 0);
lean_inc(v_a_1217_);
lean_dec_ref_known(v___x_1216_, 1);
v___x_1218_ = lean_st_ref_get(v_a_1196_);
v_mctx_1219_ = lean_ctor_get(v___x_1218_, 0);
lean_inc_ref(v_mctx_1219_);
lean_dec(v___x_1218_);
v___x_1220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1220_, 0, v_val_1211_);
lean_ctor_set(v___x_1220_, 1, v_mctx_1219_);
v___f_1221_ = lean_alloc_closure((void*)(l_Lean_Meta_LibrarySearch_librarySearchSymm___lam__0), 2, 1);
lean_closure_set(v___f_1221_, 0, v___x_1220_);
v___x_1222_ = lean_st_ref_take(v_a_1196_);
v_cache_1223_ = lean_ctor_get(v___x_1222_, 1);
v_zetaDeltaFVarIds_1224_ = lean_ctor_get(v___x_1222_, 2);
v_postponed_1225_ = lean_ctor_get(v___x_1222_, 3);
v_diag_1226_ = lean_ctor_get(v___x_1222_, 4);
v_isSharedCheck_1236_ = !lean_is_exclusive(v___x_1222_);
if (v_isSharedCheck_1236_ == 0)
{
lean_object* v_unused_1237_; 
v_unused_1237_ = lean_ctor_get(v___x_1222_, 0);
lean_dec(v_unused_1237_);
v___x_1228_ = v___x_1222_;
v_isShared_1229_ = v_isSharedCheck_1236_;
goto v_resetjp_1227_;
}
else
{
lean_inc(v_diag_1226_);
lean_inc(v_postponed_1225_);
lean_inc(v_zetaDeltaFVarIds_1224_);
lean_inc(v_cache_1223_);
lean_dec(v___x_1222_);
v___x_1228_ = lean_box(0);
v_isShared_1229_ = v_isSharedCheck_1236_;
goto v_resetjp_1227_;
}
v_resetjp_1227_:
{
lean_object* v___x_1231_; 
if (v_isShared_1229_ == 0)
{
lean_ctor_set(v___x_1228_, 0, v_mctx_1205_);
v___x_1231_ = v___x_1228_;
goto v_reusejp_1230_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v_mctx_1205_);
lean_ctor_set(v_reuseFailAlloc_1235_, 1, v_cache_1223_);
lean_ctor_set(v_reuseFailAlloc_1235_, 2, v_zetaDeltaFVarIds_1224_);
lean_ctor_set(v_reuseFailAlloc_1235_, 3, v_postponed_1225_);
lean_ctor_set(v_reuseFailAlloc_1235_, 4, v_diag_1226_);
v___x_1231_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1230_;
}
v_reusejp_1230_:
{
lean_object* v___x_1232_; lean_object* v___x_1233_; uint8_t v_tag_1234_; 
v___x_1232_ = lean_st_ref_put(v_a_1196_, v___x_1231_);
v___x_1233_ = l_Lean_Meta_LibrarySearch_interleaveWith___redArg(v___f_1207_, v_a_1203_, v___f_1221_, v_a_1217_);
lean_dec(v_a_1217_);
lean_dec(v_a_1203_);
v_tag_1234_ = 0;
struct lean_results_1 _res = {v___x_1233_, v_tag_1234_};
return _res;
}
}
}
else
{
lean_object* v_a_1238_; uint8_t v_tag_1239_; 
lean_dec(v_val_1211_);
lean_dec_ref(v___f_1207_);
lean_dec_ref(v_mctx_1205_);
lean_dec(v_a_1203_);
v_a_1238_ = lean_ctor_get(v___x_1216_, 0);
lean_inc(v_a_1238_);
lean_dec_ref_known(v___x_1216_, 1);
v_tag_1239_ = 1;
struct lean_results_1 _res = {v_a_1238_, v_tag_1239_};
return _res;
}
}
else
{
uint8_t v_tag_1240_; 
lean_dec(v_val_1211_);
lean_dec_ref(v___f_1207_);
lean_dec_ref(v_mctx_1205_);
lean_dec(v_a_1203_);
lean_dec_ref(v_searchFn_1193_);
v_tag_1240_ = 1;
struct lean_results_1 _res = {v___y_1212_, v_tag_1240_};
return _res;
}
}
else
{
size_t v_sz_1241_; size_t v___x_1242_; lean_object* v___x_1243_; uint8_t v_tag_1244_; 
lean_dec(v___y_1209_);
lean_dec_ref(v___f_1207_);
lean_dec_ref(v_mctx_1205_);
lean_dec_ref(v_searchFn_1193_);
v_sz_1241_ = lean_array_size(v_a_1203_);
v___x_1242_ = ((size_t)0ULL);
v___x_1243_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LibrarySearch_librarySearchSymm_spec__2(v___x_1206_, v_sz_1241_, v___x_1242_, v_a_1203_);
v_tag_1244_ = 0;
struct lean_results_1 _res = {v___x_1243_, v_tag_1244_};
return _res;
}
}
else
{
uint8_t v_tag_1245_; 
lean_dec_ref(v___f_1207_);
lean_dec_ref_known(v___x_1206_, 2);
lean_dec_ref(v_mctx_1205_);
lean_dec(v_a_1203_);
lean_dec_ref(v_searchFn_1193_);
v_tag_1245_ = 1;
struct lean_results_1 _res = {v___y_1209_, v_tag_1245_};
return _res;
}
}
else
{
lean_object* v_a_1246_; uint8_t v_tag_1247_; 
lean_dec(v_goal_1194_);
lean_dec_ref(v_searchFn_1193_);
v_a_1246_ = lean_ctor_get(v___x_1202_, 0);
lean_inc(v_a_1246_);
lean_dec_ref_known(v___x_1202_, 1);
v_tag_1247_ = 1;
struct lean_results_1 _res = {v_a_1246_, v_tag_1247_};
return _res;
}
}
else
{
uint8_t v_tag_1248_; 
lean_dec(v_goal_1194_);
lean_dec_ref(v_searchFn_1193_);
v_tag_1248_ = 1;
struct lean_results_1 _res = {v___y_1200_, v_tag_1248_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_librarySearchSymm___boxed(lean_object* v_searchFn_1249_, lean_object* v_goal_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_){
_start:
{
lean_object* v_res_1256_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_librarySearchSymm(v_searchFn_1249_, v_goal_1250_, v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_);
v_res_1256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1256_, 0, _res.v0);
}
lean_dec(v_a_1254_);
lean_dec_ref(v_a_1253_);
lean_dec(v_a_1252_);
lean_dec_ref(v_a_1251_);
return v_res_1256_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__0(lean_object* v_e_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_){
_start:
{
lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; 
v___x_1267_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__0___closed__1));
v___x_1268_ = lean_unsigned_to_nat(1u);
v___x_1269_ = lean_mk_empty_array_with_capacity(v___x_1268_);
v___x_1270_ = lean_array_push(v___x_1269_, v_e_1261_);
return l_Lean_Meta_mkAppM(v___x_1267_, v___x_1270_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__0___boxed(lean_object* v_e_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_){
_start:
{
lean_object* v_res_1279_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__0(v_e_1273_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_);
v_res_1279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1279_, 0, _res.v0);
}
lean_dec(v___y_1277_);
lean_dec_ref(v___y_1276_);
lean_dec(v___y_1275_);
lean_dec_ref(v___y_1274_);
return v_res_1279_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__1(lean_object* v_e_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_){
_start:
{
lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; 
v___x_1290_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__1___closed__1));
v___x_1291_ = lean_unsigned_to_nat(1u);
v___x_1292_ = lean_mk_empty_array_with_capacity(v___x_1291_);
v___x_1293_ = lean_array_push(v___x_1292_, v_e_1284_);
return l_Lean_Meta_mkAppM(v___x_1290_, v___x_1293_, v___y_1285_, v___y_1286_, v___y_1287_, v___y_1288_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__1___boxed(lean_object* v_e_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_){
_start:
{
lean_object* v_res_1302_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___lam__1(v_e_1296_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_);
v_res_1302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1302_, 0, _res.v0);
}
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1299_);
lean_dec(v___y_1298_);
lean_dec_ref(v___y_1297_);
return v_res_1302_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma(lean_object* v_lem_1305_, uint8_t v_mod_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_){
_start:
{
lean_object* v___f_1312_; lean_object* v___f_1313_; lean_object* v___y_1314_; uint8_t v___y_1315_; 
v___f_1312_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___closed__0));
v___f_1313_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_mkConstWithFreshMVarLevels(v_lem_1305_, v_a_1307_, v_a_1308_, v_a_1309_, v_a_1310_);
v___y_1314_ = _res.v0;
v___y_1315_ = _res.v1;
}
if (v___y_1315_ == 0)
{
switch(v_mod_1306_)
{
case 0:
{
struct lean_results_1 _res = {v___y_1314_, v___y_1315_};
return _res;
}
case 1:
{
return l_Lean_Meta_mapForallTelescope(v___f_1312_, v___y_1314_, v_a_1307_, v_a_1308_, v_a_1309_, v_a_1310_);
}
case 2:
{
return l_Lean_Meta_mapForallTelescope(v___f_1313_, v___y_1314_, v_a_1307_, v_a_1308_, v_a_1309_, v_a_1310_);
}
default: LEAN_UNREACHABLE();
}
}
else
{
struct lean_results_1 _res = {v___y_1314_, v___y_1315_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma___boxed(lean_object* v_lem_1320_, lean_object* v_mod_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_){
_start:
{
uint8_t v_mod_boxed_1327_; lean_object* v_res_1328_; 
v_mod_boxed_1327_ = lean_unbox(v_mod_1321_);
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma(v_lem_1320_, v_mod_boxed_1327_, v_a_1322_, v_a_1323_, v_a_1324_, v_a_1325_);
v_res_1328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1328_, 0, _res.v0);
}
lean_dec(v_a_1325_);
lean_dec_ref(v_a_1324_);
lean_dec(v_a_1323_);
lean_dec_ref(v_a_1322_);
return v_res_1328_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_isVar(lean_object* v_e_1329_){
_start:
{
switch(lean_ptr_tag(v_e_1329_))
{
case 0:
{
uint8_t v___x_1330_; 
v___x_1330_ = 1;
return v___x_1330_;
}
case 1:
{
uint8_t v___x_1331_; 
v___x_1331_ = 1;
return v___x_1331_;
}
case 2:
{
uint8_t v___x_1332_; 
v___x_1332_ = 1;
return v___x_1332_;
}
default: 
{
uint8_t v___x_1333_; 
v___x_1333_ = 0;
return v___x_1333_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_isVar___boxed(lean_object* v_e_1334_){
_start:
{
uint8_t v_res_1335_; lean_object* v_r_1336_; 
v_res_1335_ = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_isVar(v_e_1334_);
lean_dec_ref(v_e_1334_);
v_r_1336_ = lean_box(v_res_1335_);
return v_r_1336_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; 
v___x_1337_ = lean_unsigned_to_nat(32u);
v___x_1338_ = lean_mk_empty_array_with_capacity(v___x_1337_);
v___x_1339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1339_, 0, v___x_1338_);
return v___x_1339_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; 
v___x_1340_ = ((size_t)5ULL);
v___x_1341_ = lean_unsigned_to_nat(0u);
v___x_1342_ = lean_unsigned_to_nat(32u);
v___x_1343_ = lean_mk_empty_array_with_capacity(v___x_1342_);
v___x_1344_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg___closed__0);
v___x_1345_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1345_, 0, v___x_1344_);
lean_ctor_set(v___x_1345_, 1, v___x_1343_);
lean_ctor_set(v___x_1345_, 2, v___x_1341_);
lean_ctor_set(v___x_1345_, 3, v___x_1341_);
lean_ctor_set_usize(v___x_1345_, 4, v___x_1340_);
return v___x_1345_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg(lean_object* v___y_1346_){
_start:
{
lean_object* v___x_1348_; lean_object* v_traceState_1349_; lean_object* v_traces_1350_; lean_object* v___x_1351_; lean_object* v_traceState_1352_; lean_object* v_env_1353_; lean_object* v_nextMacroScope_1354_; lean_object* v_ngen_1355_; lean_object* v_auxDeclNGen_1356_; lean_object* v_cache_1357_; lean_object* v_recordedDeps_1358_; lean_object* v_messages_1359_; lean_object* v_infoState_1360_; lean_object* v_snapshotTasks_1361_; lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1380_; 
v___x_1348_ = lean_st_ref_get(v___y_1346_);
v_traceState_1349_ = lean_ctor_get(v___x_1348_, 4);
lean_inc_ref(v_traceState_1349_);
lean_dec(v___x_1348_);
v_traces_1350_ = lean_ctor_get(v_traceState_1349_, 0);
lean_inc_ref(v_traces_1350_);
lean_dec_ref(v_traceState_1349_);
v___x_1351_ = lean_st_ref_take(v___y_1346_);
v_traceState_1352_ = lean_ctor_get(v___x_1351_, 4);
v_env_1353_ = lean_ctor_get(v___x_1351_, 0);
v_nextMacroScope_1354_ = lean_ctor_get(v___x_1351_, 1);
v_ngen_1355_ = lean_ctor_get(v___x_1351_, 2);
v_auxDeclNGen_1356_ = lean_ctor_get(v___x_1351_, 3);
v_cache_1357_ = lean_ctor_get(v___x_1351_, 5);
v_recordedDeps_1358_ = lean_ctor_get(v___x_1351_, 6);
v_messages_1359_ = lean_ctor_get(v___x_1351_, 7);
v_infoState_1360_ = lean_ctor_get(v___x_1351_, 8);
v_snapshotTasks_1361_ = lean_ctor_get(v___x_1351_, 9);
v_isSharedCheck_1380_ = !lean_is_exclusive(v___x_1351_);
if (v_isSharedCheck_1380_ == 0)
{
v___x_1363_ = v___x_1351_;
v_isShared_1364_ = v_isSharedCheck_1380_;
goto v_resetjp_1362_;
}
else
{
lean_inc(v_snapshotTasks_1361_);
lean_inc(v_infoState_1360_);
lean_inc(v_messages_1359_);
lean_inc(v_recordedDeps_1358_);
lean_inc(v_cache_1357_);
lean_inc(v_traceState_1352_);
lean_inc(v_auxDeclNGen_1356_);
lean_inc(v_ngen_1355_);
lean_inc(v_nextMacroScope_1354_);
lean_inc(v_env_1353_);
lean_dec(v___x_1351_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1380_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
uint64_t v_tid_1365_; lean_object* v___x_1367_; uint8_t v_isShared_1368_; uint8_t v_isSharedCheck_1378_; 
v_tid_1365_ = lean_ctor_get_uint64(v_traceState_1352_, sizeof(void*)*1);
v_isSharedCheck_1378_ = !lean_is_exclusive(v_traceState_1352_);
if (v_isSharedCheck_1378_ == 0)
{
lean_object* v_unused_1379_; 
v_unused_1379_ = lean_ctor_get(v_traceState_1352_, 0);
lean_dec(v_unused_1379_);
v___x_1367_ = v_traceState_1352_;
v_isShared_1368_ = v_isSharedCheck_1378_;
goto v_resetjp_1366_;
}
else
{
lean_dec(v_traceState_1352_);
v___x_1367_ = lean_box(0);
v_isShared_1368_ = v_isSharedCheck_1378_;
goto v_resetjp_1366_;
}
v_resetjp_1366_:
{
lean_object* v___x_1369_; lean_object* v___x_1371_; 
v___x_1369_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg___closed__1);
if (v_isShared_1368_ == 0)
{
lean_ctor_set(v___x_1367_, 0, v___x_1369_);
v___x_1371_ = v___x_1367_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1377_; 
v_reuseFailAlloc_1377_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1377_, 0, v___x_1369_);
lean_ctor_set_uint64(v_reuseFailAlloc_1377_, sizeof(void*)*1, v_tid_1365_);
v___x_1371_ = v_reuseFailAlloc_1377_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
lean_object* v___x_1373_; 
if (v_isShared_1364_ == 0)
{
lean_ctor_set(v___x_1363_, 4, v___x_1371_);
v___x_1373_ = v___x_1363_;
goto v_reusejp_1372_;
}
else
{
lean_object* v_reuseFailAlloc_1376_; 
v_reuseFailAlloc_1376_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1376_, 0, v_env_1353_);
lean_ctor_set(v_reuseFailAlloc_1376_, 1, v_nextMacroScope_1354_);
lean_ctor_set(v_reuseFailAlloc_1376_, 2, v_ngen_1355_);
lean_ctor_set(v_reuseFailAlloc_1376_, 3, v_auxDeclNGen_1356_);
lean_ctor_set(v_reuseFailAlloc_1376_, 4, v___x_1371_);
lean_ctor_set(v_reuseFailAlloc_1376_, 5, v_cache_1357_);
lean_ctor_set(v_reuseFailAlloc_1376_, 6, v_recordedDeps_1358_);
lean_ctor_set(v_reuseFailAlloc_1376_, 7, v_messages_1359_);
lean_ctor_set(v_reuseFailAlloc_1376_, 8, v_infoState_1360_);
lean_ctor_set(v_reuseFailAlloc_1376_, 9, v_snapshotTasks_1361_);
v___x_1373_ = v_reuseFailAlloc_1376_;
goto v_reusejp_1372_;
}
v_reusejp_1372_:
{
lean_object* v___x_1374_; uint8_t v_tag_1375_; 
v___x_1374_ = lean_st_ref_put(v___y_1346_, v___x_1373_);
v_tag_1375_ = 0;
struct lean_results_1 _res = {v_traces_1350_, v_tag_1375_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg___boxed(lean_object* v___y_1381_, lean_object* v___y_1382_){
_start:
{
lean_object* v_res_1383_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg(v___y_1381_);
v_res_1383_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1383_, 0, _res.v0);
}
lean_dec(v___y_1381_);
return v_res_1383_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0(lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg(v___y_1387_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___boxed(lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_){
_start:
{
lean_object* v_res_1396_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0(v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_);
v_res_1396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1396_, 0, _res.v0);
}
lean_dec(v___y_1394_);
lean_dec_ref(v___y_1393_);
lean_dec(v___y_1392_);
lean_dec_ref(v___y_1391_);
return v_res_1396_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__1(lean_object* v_opts_1397_, lean_object* v_opt_1398_){
_start:
{
lean_object* v_name_1399_; lean_object* v_defValue_1400_; lean_object* v_map_1401_; lean_object* v___x_1402_; 
v_name_1399_ = lean_ctor_get(v_opt_1398_, 0);
v_defValue_1400_ = lean_ctor_get(v_opt_1398_, 1);
v_map_1401_ = lean_ctor_get(v_opts_1397_, 0);
v___x_1402_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1401_, v_name_1399_);
if (!lean_is_scalar(v___x_1402_))
{
lean_object* v_val_1404_; 
v_val_1404_ = lean_ctor_get(v___x_1402_, 0);
lean_inc(v_val_1404_);
lean_dec_ref_known(v___x_1402_, 1);
if (lean_obj_tag(v_val_1404_) == 1)
{
uint8_t v_v_1405_; 
v_v_1405_ = lean_ctor_get_uint8(v_val_1404_, 0);
lean_dec_ref_known(v_val_1404_, 0);
return v_v_1405_;
}
else
{
uint8_t v___x_1406_; 
lean_dec(v_val_1404_);
v___x_1406_ = lean_unbox(v_defValue_1400_);
return v___x_1406_;
}
}
else
{
uint8_t v___x_1403_; 
v___x_1403_ = lean_unbox(v_defValue_1400_);
return v___x_1403_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__1___boxed(lean_object* v_opts_1407_, lean_object* v_opt_1408_){
_start:
{
uint8_t v_res_1409_; lean_object* v_r_1410_; 
v_res_1409_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__1(v_opts_1407_, v_opt_1408_);
lean_dec_ref(v_opt_1408_);
lean_dec_ref(v_opts_1407_);
v_r_1410_ = lean_box(v_res_1409_);
return v_r_1410_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1412_; lean_object* v___x_1413_; 
v___x_1412_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__0));
v___x_1413_ = l_Lean_stringToMessageData(v___x_1412_);
return v___x_1413_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1415_; lean_object* v___x_1416_; 
v___x_1415_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__2));
v___x_1416_ = l_Lean_stringToMessageData(v___x_1415_);
return v___x_1416_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0(lean_object* v_fst_1432_, uint8_t v_snd_1433_, lean_object* v_x_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_){
_start:
{
lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___y_1444_; 
v___x_1440_ = lean_obj_once(&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__1, &l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__1);
v___x_1441_ = l_Lean_MessageData_ofName(v_fst_1432_);
v___x_1442_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1442_, 0, v___x_1440_);
lean_ctor_set(v___x_1442_, 1, v___x_1441_);
switch(v_snd_1433_)
{
case 0:
{
lean_object* v___x_1449_; 
v___x_1449_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__6));
v___y_1444_ = v___x_1449_;
goto v___jp_1443_;
}
case 1:
{
lean_object* v___x_1450_; 
v___x_1450_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__9));
v___y_1444_ = v___x_1450_;
goto v___jp_1443_;
}
case 2:
{
lean_object* v___x_1451_; 
v___x_1451_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__12));
v___y_1444_ = v___x_1451_;
goto v___jp_1443_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1443_:
{
lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; uint8_t v_tag_1448_; 
lean_inc_ref(v___y_1444_);
v___x_1445_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1445_, 0, v___x_1442_);
lean_ctor_set(v___x_1445_, 1, v___y_1444_);
v___x_1446_ = lean_obj_once(&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__3, &l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__3);
v___x_1447_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1447_, 0, v___x_1445_);
lean_ctor_set(v___x_1447_, 1, v___x_1446_);
v_tag_1448_ = 0;
struct lean_results_1 _res = {v___x_1447_, v_tag_1448_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___boxed(lean_object* v_fst_1452_, lean_object* v_snd_1453_, lean_object* v_x_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_){
_start:
{
uint8_t v_snd_9935__boxed_1460_; lean_object* v_res_1461_; 
v_snd_9935__boxed_1460_ = lean_unbox(v_snd_1453_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0(v_fst_1452_, v_snd_9935__boxed_1460_, v_x_1454_, v___y_1455_, v___y_1456_, v___y_1457_, v___y_1458_);
v_res_1461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1461_, 0, _res.v0);
}
lean_dec(v___y_1458_);
lean_dec_ref(v___y_1457_);
lean_dec(v___y_1456_);
lean_dec_ref(v___y_1455_);
lean_dec_ref(v_x_1454_);
return v_res_1461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__5(lean_object* v_opts_1462_, lean_object* v_opt_1463_){
_start:
{
lean_object* v_name_1464_; lean_object* v_defValue_1465_; lean_object* v_map_1466_; lean_object* v___x_1467_; 
v_name_1464_ = lean_ctor_get(v_opt_1463_, 0);
v_defValue_1465_ = lean_ctor_get(v_opt_1463_, 1);
v_map_1466_ = lean_ctor_get(v_opts_1462_, 0);
v___x_1467_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1466_, v_name_1464_);
if (!lean_is_scalar(v___x_1467_))
{
lean_object* v_val_1468_; 
v_val_1468_ = lean_ctor_get(v___x_1467_, 0);
lean_inc(v_val_1468_);
lean_dec_ref_known(v___x_1467_, 1);
if (lean_obj_tag(v_val_1468_) == 3)
{
lean_object* v_v_1469_; 
v_v_1469_ = lean_ctor_get(v_val_1468_, 0);
lean_inc(v_v_1469_);
lean_dec_ref_known(v_val_1468_, 1);
return v_v_1469_;
}
else
{
lean_dec(v_val_1468_);
lean_inc(v_defValue_1465_);
return v_defValue_1465_;
}
}
else
{
lean_inc(v_defValue_1465_);
return v_defValue_1465_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__5___boxed(lean_object* v_opts_1470_, lean_object* v_opt_1471_){
_start:
{
lean_object* v_res_1472_; 
v_res_1472_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__5(v_opts_1470_, v_opt_1471_);
lean_dec_ref(v_opt_1471_);
lean_dec_ref(v_opts_1470_);
return v_res_1472_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__3___redArg(lean_object* v_x_1473_){
_start:
{
if (lean_ptr_tag(v_x_1473_) == 0)
{
lean_object* v_a_1475_; uint8_t v_tag_1476_; 
v_a_1475_ = lean_ctor_get(v_x_1473_, 0);
v_tag_1476_ = 1;
lean_inc(v_a_1475_);
struct lean_results_1 _res = {v_a_1475_, v_tag_1476_};
return _res;
}
else
{
lean_object* v_a_1477_; uint8_t v_tag_1478_; 
v_a_1477_ = lean_ctor_get(v_x_1473_, 0);
v_tag_1478_ = 0;
lean_inc(v_a_1477_);
struct lean_results_1 _res = {v_a_1477_, v_tag_1478_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__3___redArg___boxed(lean_object* v_x_1479_, lean_object* v___y_1480_){
_start:
{
lean_object* v_res_1481_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__3___redArg(v_x_1479_);
v_res_1481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1481_, 0, _res.v0);
}
lean_dec_ref(v_x_1479_);
return v_res_1481_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__2_spec__3(size_t v_sz_1482_, size_t v_i_1483_, lean_object* v_bs_1484_){
_start:
{
uint8_t v___x_1485_; 
v___x_1485_ = lean_usize_dec_lt(v_i_1483_, v_sz_1482_);
if (v___x_1485_ == 0)
{
return v_bs_1484_;
}
else
{
lean_object* v_v_1486_; lean_object* v_msg_1487_; lean_object* v___x_1488_; lean_object* v_bs_x27_1489_; size_t v___x_1490_; size_t v___x_1491_; lean_object* v___x_1492_; 
v_v_1486_ = lean_array_uget_borrowed(v_bs_1484_, v_i_1483_);
v_msg_1487_ = lean_ctor_get(v_v_1486_, 1);
lean_inc_ref(v_msg_1487_);
v___x_1488_ = lean_unsigned_to_nat(0u);
v_bs_x27_1489_ = lean_array_uset(v_bs_1484_, v_i_1483_, v___x_1488_);
v___x_1490_ = ((size_t)1ULL);
v___x_1491_ = lean_usize_add(v_i_1483_, v___x_1490_);
v___x_1492_ = lean_array_uset(v_bs_x27_1489_, v_i_1483_, v_msg_1487_);
v_i_1483_ = v___x_1491_;
v_bs_1484_ = v___x_1492_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__2_spec__3___boxed(lean_object* v_sz_1494_, lean_object* v_i_1495_, lean_object* v_bs_1496_){
_start:
{
size_t v_sz_boxed_1497_; size_t v_i_boxed_1498_; lean_object* v_res_1499_; 
v_sz_boxed_1497_ = lean_unbox_usize(v_sz_1494_);
lean_dec(v_sz_1494_);
v_i_boxed_1498_ = lean_unbox_usize(v_i_1495_);
lean_dec(v_i_1495_);
v_res_1499_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__2_spec__3(v_sz_boxed_1497_, v_i_boxed_1498_, v_bs_1496_);
return v_res_1499_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__2(lean_object* v_oldTraces_1500_, lean_object* v_data_1501_, lean_object* v_ref_1502_, lean_object* v_msg_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_){
_start:
{
lean_object* v_toCold_1509_; lean_object* v_currRecDepth_1510_; lean_object* v_ref_1511_; uint16_t v_optionFlags_1512_; uint8_t v_suppressElabErrors_1513_; uint8_t v_checkDeprecated_1514_; uint8_t v_isRecordingDeps_1515_; lean_object* v_ref_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v_traceState_1519_; lean_object* v_traces_1520_; lean_object* v___x_1521_; size_t v_sz_1522_; size_t v___x_1523_; lean_object* v___x_1524_; lean_object* v_msg_1525_; lean_object* v___y_1526_; uint8_t v___y_1527_; lean_object* v___x_1528_; lean_object* v_traceState_1529_; lean_object* v_env_1530_; lean_object* v_nextMacroScope_1531_; lean_object* v_ngen_1532_; lean_object* v_auxDeclNGen_1533_; lean_object* v_cache_1534_; lean_object* v_recordedDeps_1535_; lean_object* v_messages_1536_; lean_object* v_infoState_1537_; lean_object* v_snapshotTasks_1538_; lean_object* v___x_1540_; uint8_t v_isShared_1541_; uint8_t v_isSharedCheck_1559_; 
v_toCold_1509_ = lean_ctor_get(v___y_1506_, 0);
v_currRecDepth_1510_ = lean_ctor_get(v___y_1506_, 1);
v_ref_1511_ = lean_ctor_get(v___y_1506_, 2);
v_optionFlags_1512_ = lean_ctor_get_uint16(v___y_1506_, sizeof(void*)*3);
v_suppressElabErrors_1513_ = lean_ctor_get_uint8(v___y_1506_, sizeof(void*)*3 + 2);
v_checkDeprecated_1514_ = lean_ctor_get_uint8(v___y_1506_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1515_ = lean_ctor_get_uint8(v___y_1506_, sizeof(void*)*3 + 4);
v_ref_1516_ = l_Lean_replaceRef(v_ref_1502_, v_ref_1511_);
lean_inc(v_currRecDepth_1510_);
lean_inc_ref(v_toCold_1509_);
v___x_1517_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1517_, 0, v_toCold_1509_);
lean_ctor_set(v___x_1517_, 1, v_currRecDepth_1510_);
lean_ctor_set(v___x_1517_, 2, v_ref_1516_);
lean_ctor_set_uint16(v___x_1517_, sizeof(void*)*3, v_optionFlags_1512_);
lean_ctor_set_uint8(v___x_1517_, sizeof(void*)*3 + 2, v_suppressElabErrors_1513_);
lean_ctor_set_uint8(v___x_1517_, sizeof(void*)*3 + 3, v_checkDeprecated_1514_);
lean_ctor_set_uint8(v___x_1517_, sizeof(void*)*3 + 4, v_isRecordingDeps_1515_);
v___x_1518_ = lean_st_ref_get(v___y_1507_);
v_traceState_1519_ = lean_ctor_get(v___x_1518_, 4);
lean_inc_ref(v_traceState_1519_);
lean_dec(v___x_1518_);
v_traces_1520_ = lean_ctor_get(v_traceState_1519_, 0);
lean_inc_ref(v_traces_1520_);
lean_dec_ref(v_traceState_1519_);
v___x_1521_ = l_Lean_PersistentArray_toArray___redArg(v_traces_1520_);
lean_dec_ref(v_traces_1520_);
v_sz_1522_ = lean_array_size(v___x_1521_);
v___x_1523_ = ((size_t)0ULL);
v___x_1524_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__2_spec__3(v_sz_1522_, v___x_1523_, v___x_1521_);
v_msg_1525_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_1525_, 0, v_data_1501_);
lean_ctor_set(v_msg_1525_, 1, v_msg_1503_);
lean_ctor_set(v_msg_1525_, 2, v___x_1524_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0_spec__0(v_msg_1525_, v___y_1504_, v___y_1505_, v___x_1517_, v___y_1507_);
v___y_1526_ = _res.v0;
v___y_1527_ = _res.v1;
}
lean_dec_ref_known(v___x_1517_, 3);
v___x_1528_ = lean_st_ref_take(v___y_1507_);
v_traceState_1529_ = lean_ctor_get(v___x_1528_, 4);
v_env_1530_ = lean_ctor_get(v___x_1528_, 0);
v_nextMacroScope_1531_ = lean_ctor_get(v___x_1528_, 1);
v_ngen_1532_ = lean_ctor_get(v___x_1528_, 2);
v_auxDeclNGen_1533_ = lean_ctor_get(v___x_1528_, 3);
v_cache_1534_ = lean_ctor_get(v___x_1528_, 5);
v_recordedDeps_1535_ = lean_ctor_get(v___x_1528_, 6);
v_messages_1536_ = lean_ctor_get(v___x_1528_, 7);
v_infoState_1537_ = lean_ctor_get(v___x_1528_, 8);
v_snapshotTasks_1538_ = lean_ctor_get(v___x_1528_, 9);
v_isSharedCheck_1559_ = !lean_is_exclusive(v___x_1528_);
if (v_isSharedCheck_1559_ == 0)
{
v___x_1540_ = v___x_1528_;
v_isShared_1541_ = v_isSharedCheck_1559_;
goto v_resetjp_1539_;
}
else
{
lean_inc(v_snapshotTasks_1538_);
lean_inc(v_infoState_1537_);
lean_inc(v_messages_1536_);
lean_inc(v_recordedDeps_1535_);
lean_inc(v_cache_1534_);
lean_inc(v_traceState_1529_);
lean_inc(v_auxDeclNGen_1533_);
lean_inc(v_ngen_1532_);
lean_inc(v_nextMacroScope_1531_);
lean_inc(v_env_1530_);
lean_dec(v___x_1528_);
v___x_1540_ = lean_box(0);
v_isShared_1541_ = v_isSharedCheck_1559_;
goto v_resetjp_1539_;
}
v_resetjp_1539_:
{
uint64_t v_tid_1542_; lean_object* v___x_1544_; uint8_t v_isShared_1545_; uint8_t v_isSharedCheck_1557_; 
v_tid_1542_ = lean_ctor_get_uint64(v_traceState_1529_, sizeof(void*)*1);
v_isSharedCheck_1557_ = !lean_is_exclusive(v_traceState_1529_);
if (v_isSharedCheck_1557_ == 0)
{
lean_object* v_unused_1558_; 
v_unused_1558_ = lean_ctor_get(v_traceState_1529_, 0);
lean_dec(v_unused_1558_);
v___x_1544_ = v_traceState_1529_;
v_isShared_1545_ = v_isSharedCheck_1557_;
goto v_resetjp_1543_;
}
else
{
lean_dec(v_traceState_1529_);
v___x_1544_ = lean_box(0);
v_isShared_1545_ = v_isSharedCheck_1557_;
goto v_resetjp_1543_;
}
v_resetjp_1543_:
{
lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1550_; 
v___x_1546_ = lean_box(0);
v___x_1547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1547_, 0, v_ref_1502_);
lean_ctor_set(v___x_1547_, 1, v___y_1526_);
v___x_1548_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_1500_, v___x_1547_);
if (v_isShared_1545_ == 0)
{
lean_ctor_set(v___x_1544_, 0, v___x_1548_);
v___x_1550_ = v___x_1544_;
goto v_reusejp_1549_;
}
else
{
lean_object* v_reuseFailAlloc_1556_; 
v_reuseFailAlloc_1556_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1556_, 0, v___x_1548_);
lean_ctor_set_uint64(v_reuseFailAlloc_1556_, sizeof(void*)*1, v_tid_1542_);
v___x_1550_ = v_reuseFailAlloc_1556_;
goto v_reusejp_1549_;
}
v_reusejp_1549_:
{
lean_object* v___x_1552_; 
if (v_isShared_1541_ == 0)
{
lean_ctor_set(v___x_1540_, 4, v___x_1550_);
v___x_1552_ = v___x_1540_;
goto v_reusejp_1551_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v_env_1530_);
lean_ctor_set(v_reuseFailAlloc_1555_, 1, v_nextMacroScope_1531_);
lean_ctor_set(v_reuseFailAlloc_1555_, 2, v_ngen_1532_);
lean_ctor_set(v_reuseFailAlloc_1555_, 3, v_auxDeclNGen_1533_);
lean_ctor_set(v_reuseFailAlloc_1555_, 4, v___x_1550_);
lean_ctor_set(v_reuseFailAlloc_1555_, 5, v_cache_1534_);
lean_ctor_set(v_reuseFailAlloc_1555_, 6, v_recordedDeps_1535_);
lean_ctor_set(v_reuseFailAlloc_1555_, 7, v_messages_1536_);
lean_ctor_set(v_reuseFailAlloc_1555_, 8, v_infoState_1537_);
lean_ctor_set(v_reuseFailAlloc_1555_, 9, v_snapshotTasks_1538_);
v___x_1552_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1551_;
}
v_reusejp_1551_:
{
lean_object* v___x_1553_; uint8_t v_tag_1554_; 
v___x_1553_ = lean_st_ref_put(v___y_1507_, v___x_1552_);
v_tag_1554_ = 0;
struct lean_results_1 _res = {v___x_1546_, v_tag_1554_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__2___boxed(lean_object* v_oldTraces_1560_, lean_object* v_data_1561_, lean_object* v_ref_1562_, lean_object* v_msg_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_){
_start:
{
lean_object* v_res_1569_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__2(v_oldTraces_1560_, v_data_1561_, v_ref_1562_, v_msg_1563_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_);
v_res_1569_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1569_, 0, _res.v0);
}
lean_dec(v___y_1567_);
lean_dec_ref(v___y_1566_);
lean_dec(v___y_1565_);
lean_dec_ref(v___y_1564_);
return v_res_1569_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__4(lean_object* v_e_1570_){
_start:
{
if (lean_ptr_tag(v_e_1570_) == 0)
{
uint8_t v___x_1571_; 
v___x_1571_ = 2;
return v___x_1571_;
}
else
{
uint8_t v___x_1572_; 
v___x_1572_ = 0;
return v___x_1572_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__4___boxed(lean_object* v_e_1573_){
_start:
{
uint8_t v_res_1574_; lean_object* v_r_1575_; 
v_res_1574_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__4(v_e_1573_);
lean_dec_ref(v_e_1573_);
v_r_1575_ = lean_box(v_res_1574_);
return v_r_1575_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2___closed__1(void){
_start:
{
lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1577_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2___closed__0));
v___x_1578_ = l_Lean_stringToMessageData(v___x_1577_);
return v___x_1578_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2(lean_object* v_cls_1579_, uint8_t v_collapsed_1580_, lean_object* v_tag_1581_, lean_object* v_opts_1582_, uint8_t v_clsEnabled_1583_, lean_object* v_oldTraces_1584_, lean_object* v_msg_1585_, lean_object* v_resStartStop_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_){
_start:
{
lean_object* v_fst_1592_; lean_object* v_snd_1593_; lean_object* v___y_1595_; lean_object* v___y_1596_; lean_object* v_data_1597_; lean_object* v_fst_1603_; lean_object* v_snd_1604_; lean_object* v___x_1605_; uint8_t v___x_1606_; lean_object* v___y_1608_; lean_object* v_a_1609_; uint8_t v___y_1624_; double v___y_1657_; 
v_fst_1592_ = lean_ctor_get(v_resStartStop_1586_, 0);
lean_inc(v_fst_1592_);
v_snd_1593_ = lean_ctor_get(v_resStartStop_1586_, 1);
lean_inc(v_snd_1593_);
lean_dec_ref(v_resStartStop_1586_);
v_fst_1603_ = lean_ctor_get(v_snd_1593_, 0);
lean_inc(v_fst_1603_);
v_snd_1604_ = lean_ctor_get(v_snd_1593_, 1);
lean_inc(v_snd_1604_);
lean_dec(v_snd_1593_);
v___x_1605_ = l_Lean_trace_profiler;
v___x_1606_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__1(v_opts_1582_, v___x_1605_);
if (v___x_1606_ == 0)
{
v___y_1624_ = v___x_1606_;
goto v___jp_1623_;
}
else
{
lean_object* v___x_1662_; uint8_t v___x_1663_; 
v___x_1662_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1663_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__1(v_opts_1582_, v___x_1662_);
if (v___x_1663_ == 0)
{
lean_object* v___x_1664_; lean_object* v___x_1665_; double v___x_1666_; double v___x_1667_; double v___x_1668_; 
v___x_1664_ = l_Lean_trace_profiler_threshold;
v___x_1665_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__5(v_opts_1582_, v___x_1664_);
v___x_1666_ = lean_float_of_nat(v___x_1665_);
lean_dec(v___x_1665_);
v___x_1667_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1668_ = lean_float_div(v___x_1666_, v___x_1667_);
v___y_1657_ = v___x_1668_;
goto v___jp_1656_;
}
else
{
lean_object* v___x_1669_; lean_object* v___x_1670_; double v___x_1671_; 
v___x_1669_ = l_Lean_trace_profiler_threshold;
v___x_1670_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__5(v_opts_1582_, v___x_1669_);
v___x_1671_ = lean_float_of_nat(v___x_1670_);
lean_dec(v___x_1670_);
v___y_1657_ = v___x_1671_;
goto v___jp_1656_;
}
}
v___jp_1594_:
{
lean_object* v___y_1598_; uint8_t v___y_1599_; 
lean_inc(v___y_1596_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__2(v_oldTraces_1584_, v_data_1597_, v___y_1596_, v___y_1595_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_);
v___y_1598_ = _res.v0;
v___y_1599_ = _res.v1;
}
if (v___y_1599_ == 0)
{
lean_object* v___y_1600_; uint8_t v___y_1601_; 
lean_dec(v___y_1598_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__3___redArg(v_fst_1592_);
v___y_1600_ = _res.v0;
v___y_1601_ = _res.v1;
}
lean_dec(v_fst_1592_);
struct lean_results_1 _res = {v___y_1600_, v___y_1601_};
return _res;
}
else
{
uint8_t v_tag_1602_; 
lean_dec(v_fst_1592_);
v_tag_1602_ = 1;
struct lean_results_1 _res = {v___y_1598_, v_tag_1602_};
return _res;
}
}
v___jp_1607_:
{
uint8_t v_result_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; double v___x_1613_; lean_object* v_data_1614_; 
v_result_1610_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__4(v_fst_1592_);
v___x_1611_ = lean_box(v_result_1610_);
v___x_1612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1612_, 0, v___x_1611_);
v___x_1613_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1581_);
lean_inc_ref(v___x_1612_);
lean_inc(v_cls_1579_);
v_data_1614_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1614_, 0, v_cls_1579_);
lean_ctor_set(v_data_1614_, 1, v___x_1612_);
lean_ctor_set(v_data_1614_, 2, v_tag_1581_);
lean_ctor_set_float(v_data_1614_, sizeof(void*)*3, v___x_1613_);
lean_ctor_set_float(v_data_1614_, sizeof(void*)*3 + 8, v___x_1613_);
lean_ctor_set_uint8(v_data_1614_, sizeof(void*)*3 + 16, v_collapsed_1580_);
if (v___x_1606_ == 0)
{
lean_dec_ref_known(v___x_1612_, 1);
lean_dec(v_snd_1604_);
lean_dec(v_fst_1603_);
lean_dec_ref(v_tag_1581_);
lean_dec(v_cls_1579_);
v___y_1595_ = v_a_1609_;
v___y_1596_ = v___y_1608_;
v_data_1597_ = v_data_1614_;
goto v___jp_1594_;
}
else
{
lean_object* v_data_1615_; double v___x_1616_; double v___x_1617_; 
lean_dec_ref_known(v_data_1614_, 3);
v_data_1615_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1615_, 0, v_cls_1579_);
lean_ctor_set(v_data_1615_, 1, v___x_1612_);
lean_ctor_set(v_data_1615_, 2, v_tag_1581_);
v___x_1616_ = lean_unbox_float(v_fst_1603_);
lean_dec(v_fst_1603_);
lean_ctor_set_float(v_data_1615_, sizeof(void*)*3, v___x_1616_);
v___x_1617_ = lean_unbox_float(v_snd_1604_);
lean_dec(v_snd_1604_);
lean_ctor_set_float(v_data_1615_, sizeof(void*)*3 + 8, v___x_1617_);
lean_ctor_set_uint8(v_data_1615_, sizeof(void*)*3 + 16, v_collapsed_1580_);
v___y_1595_ = v_a_1609_;
v___y_1596_ = v___y_1608_;
v_data_1597_ = v_data_1615_;
goto v___jp_1594_;
}
}
v___jp_1618_:
{
lean_object* v_ref_1619_; lean_object* v___x_1620_; 
v_ref_1619_ = lean_ctor_get(v___y_1589_, 2);
lean_inc(v___y_1590_);
lean_inc_ref(v___y_1589_);
lean_inc(v___y_1588_);
lean_inc_ref(v___y_1587_);
lean_inc(v_fst_1592_);
v___x_1620_ = lean_apply_6(v_msg_1585_, v_fst_1592_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, lean_box(0));
if (lean_ptr_tag(v___x_1620_) == 0)
{
lean_object* v_a_1621_; 
v_a_1621_ = lean_ctor_get(v___x_1620_, 0);
lean_inc(v_a_1621_);
lean_dec_ref_known(v___x_1620_, 1);
v___y_1608_ = v_ref_1619_;
v_a_1609_ = v_a_1621_;
goto v___jp_1607_;
}
else
{
lean_object* v___x_1622_; 
lean_dec_ref_known(v___x_1620_, 1);
v___x_1622_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2___closed__1);
v___y_1608_ = v_ref_1619_;
v_a_1609_ = v___x_1622_;
goto v___jp_1607_;
}
}
v___jp_1623_:
{
if (v_clsEnabled_1583_ == 0)
{
if (v___y_1624_ == 0)
{
lean_object* v___x_1625_; lean_object* v_traceState_1626_; lean_object* v_env_1627_; lean_object* v_nextMacroScope_1628_; lean_object* v_ngen_1629_; lean_object* v_auxDeclNGen_1630_; lean_object* v_cache_1631_; lean_object* v_recordedDeps_1632_; lean_object* v_messages_1633_; lean_object* v_infoState_1634_; lean_object* v_snapshotTasks_1635_; lean_object* v___x_1637_; uint8_t v_isShared_1638_; uint8_t v_isSharedCheck_1655_; 
lean_dec(v_snd_1604_);
lean_dec(v_fst_1603_);
lean_dec_ref(v_msg_1585_);
lean_dec_ref(v_tag_1581_);
lean_dec(v_cls_1579_);
v___x_1625_ = lean_st_ref_take(v___y_1590_);
v_traceState_1626_ = lean_ctor_get(v___x_1625_, 4);
v_env_1627_ = lean_ctor_get(v___x_1625_, 0);
v_nextMacroScope_1628_ = lean_ctor_get(v___x_1625_, 1);
v_ngen_1629_ = lean_ctor_get(v___x_1625_, 2);
v_auxDeclNGen_1630_ = lean_ctor_get(v___x_1625_, 3);
v_cache_1631_ = lean_ctor_get(v___x_1625_, 5);
v_recordedDeps_1632_ = lean_ctor_get(v___x_1625_, 6);
v_messages_1633_ = lean_ctor_get(v___x_1625_, 7);
v_infoState_1634_ = lean_ctor_get(v___x_1625_, 8);
v_snapshotTasks_1635_ = lean_ctor_get(v___x_1625_, 9);
v_isSharedCheck_1655_ = !lean_is_exclusive(v___x_1625_);
if (v_isSharedCheck_1655_ == 0)
{
v___x_1637_ = v___x_1625_;
v_isShared_1638_ = v_isSharedCheck_1655_;
goto v_resetjp_1636_;
}
else
{
lean_inc(v_snapshotTasks_1635_);
lean_inc(v_infoState_1634_);
lean_inc(v_messages_1633_);
lean_inc(v_recordedDeps_1632_);
lean_inc(v_cache_1631_);
lean_inc(v_traceState_1626_);
lean_inc(v_auxDeclNGen_1630_);
lean_inc(v_ngen_1629_);
lean_inc(v_nextMacroScope_1628_);
lean_inc(v_env_1627_);
lean_dec(v___x_1625_);
v___x_1637_ = lean_box(0);
v_isShared_1638_ = v_isSharedCheck_1655_;
goto v_resetjp_1636_;
}
v_resetjp_1636_:
{
uint64_t v_tid_1639_; lean_object* v_traces_1640_; lean_object* v___x_1642_; uint8_t v_isShared_1643_; uint8_t v_isSharedCheck_1654_; 
v_tid_1639_ = lean_ctor_get_uint64(v_traceState_1626_, sizeof(void*)*1);
v_traces_1640_ = lean_ctor_get(v_traceState_1626_, 0);
v_isSharedCheck_1654_ = !lean_is_exclusive(v_traceState_1626_);
if (v_isSharedCheck_1654_ == 0)
{
v___x_1642_ = v_traceState_1626_;
v_isShared_1643_ = v_isSharedCheck_1654_;
goto v_resetjp_1641_;
}
else
{
lean_inc(v_traces_1640_);
lean_dec(v_traceState_1626_);
v___x_1642_ = lean_box(0);
v_isShared_1643_ = v_isSharedCheck_1654_;
goto v_resetjp_1641_;
}
v_resetjp_1641_:
{
lean_object* v___x_1644_; lean_object* v___x_1646_; 
v___x_1644_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1584_, v_traces_1640_);
lean_dec_ref(v_traces_1640_);
if (v_isShared_1643_ == 0)
{
lean_ctor_set(v___x_1642_, 0, v___x_1644_);
v___x_1646_ = v___x_1642_;
goto v_reusejp_1645_;
}
else
{
lean_object* v_reuseFailAlloc_1653_; 
v_reuseFailAlloc_1653_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1653_, 0, v___x_1644_);
lean_ctor_set_uint64(v_reuseFailAlloc_1653_, sizeof(void*)*1, v_tid_1639_);
v___x_1646_ = v_reuseFailAlloc_1653_;
goto v_reusejp_1645_;
}
v_reusejp_1645_:
{
lean_object* v___x_1648_; 
if (v_isShared_1638_ == 0)
{
lean_ctor_set(v___x_1637_, 4, v___x_1646_);
v___x_1648_ = v___x_1637_;
goto v_reusejp_1647_;
}
else
{
lean_object* v_reuseFailAlloc_1652_; 
v_reuseFailAlloc_1652_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1652_, 0, v_env_1627_);
lean_ctor_set(v_reuseFailAlloc_1652_, 1, v_nextMacroScope_1628_);
lean_ctor_set(v_reuseFailAlloc_1652_, 2, v_ngen_1629_);
lean_ctor_set(v_reuseFailAlloc_1652_, 3, v_auxDeclNGen_1630_);
lean_ctor_set(v_reuseFailAlloc_1652_, 4, v___x_1646_);
lean_ctor_set(v_reuseFailAlloc_1652_, 5, v_cache_1631_);
lean_ctor_set(v_reuseFailAlloc_1652_, 6, v_recordedDeps_1632_);
lean_ctor_set(v_reuseFailAlloc_1652_, 7, v_messages_1633_);
lean_ctor_set(v_reuseFailAlloc_1652_, 8, v_infoState_1634_);
lean_ctor_set(v_reuseFailAlloc_1652_, 9, v_snapshotTasks_1635_);
v___x_1648_ = v_reuseFailAlloc_1652_;
goto v_reusejp_1647_;
}
v_reusejp_1647_:
{
lean_object* v___x_1649_; lean_object* v___y_1650_; uint8_t v___y_1651_; 
v___x_1649_ = lean_st_ref_put(v___y_1590_, v___x_1648_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__3___redArg(v_fst_1592_);
v___y_1650_ = _res.v0;
v___y_1651_ = _res.v1;
}
lean_dec(v_fst_1592_);
struct lean_results_1 _res = {v___y_1650_, v___y_1651_};
return _res;
}
}
}
}
}
else
{
goto v___jp_1618_;
}
}
else
{
goto v___jp_1618_;
}
}
v___jp_1656_:
{
double v___x_1658_; double v___x_1659_; double v___x_1660_; uint8_t v___x_1661_; 
v___x_1658_ = lean_unbox_float(v_snd_1604_);
v___x_1659_ = lean_unbox_float(v_fst_1603_);
v___x_1660_ = lean_float_sub(v___x_1658_, v___x_1659_);
v___x_1661_ = lean_float_decLt(v___y_1657_, v___x_1660_);
v___y_1624_ = v___x_1661_;
goto v___jp_1623_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2___boxed(lean_object* v_cls_1672_, lean_object* v_collapsed_1673_, lean_object* v_tag_1674_, lean_object* v_opts_1675_, lean_object* v_clsEnabled_1676_, lean_object* v_oldTraces_1677_, lean_object* v_msg_1678_, lean_object* v_resStartStop_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_){
_start:
{
uint8_t v_collapsed_boxed_1685_; uint8_t v_clsEnabled_boxed_1686_; lean_object* v_res_1687_; 
v_collapsed_boxed_1685_ = lean_unbox(v_collapsed_1673_);
v_clsEnabled_boxed_1686_ = lean_unbox(v_clsEnabled_1676_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2(v_cls_1672_, v_collapsed_boxed_1685_, v_tag_1674_, v_opts_1675_, v_clsEnabled_boxed_1686_, v_oldTraces_1677_, v_msg_1678_, v_resStartStop_1679_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_);
v_res_1687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1687_, 0, _res.v0);
}
lean_dec(v___y_1683_);
lean_dec_ref(v___y_1682_);
lean_dec(v___y_1681_);
lean_dec_ref(v___y_1680_);
lean_dec_ref(v_opts_1675_);
return v_res_1687_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___closed__2(void){
_start:
{
lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; 
v___x_1691_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__2_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_));
v___x_1692_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___closed__1));
v___x_1693_ = l_Lean_Name_append(v___x_1692_, v___x_1691_);
return v___x_1693_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma(lean_object* v_cfg_1694_, lean_object* v_act_1695_, lean_object* v_allowFailure_1696_, lean_object* v_cand_1697_, lean_object* v_a_1698_, lean_object* v_a_1699_, lean_object* v_a_1700_, lean_object* v_a_1701_){
_start:
{
lean_object* v_fst_1703_; lean_object* v_snd_1704_; lean_object* v___x_1706_; uint8_t v_isShared_1707_; uint8_t v_isSharedCheck_1929_; 
v_fst_1703_ = lean_ctor_get(v_cand_1697_, 0);
v_snd_1704_ = lean_ctor_get(v_cand_1697_, 1);
v_isSharedCheck_1929_ = !lean_is_exclusive(v_cand_1697_);
if (v_isSharedCheck_1929_ == 0)
{
v___x_1706_ = v_cand_1697_;
v_isShared_1707_ = v_isSharedCheck_1929_;
goto v_resetjp_1705_;
}
else
{
lean_inc(v_snd_1704_);
lean_inc(v_fst_1703_);
lean_dec(v_cand_1697_);
v___x_1706_ = lean_box(0);
v_isShared_1707_ = v_isSharedCheck_1929_;
goto v_resetjp_1705_;
}
v_resetjp_1705_:
{
lean_object* v_toCold_1708_; lean_object* v_options_1709_; uint8_t v_hasTrace_1710_; 
v_toCold_1708_ = lean_ctor_get(v_a_1700_, 0);
v_options_1709_ = lean_ctor_get(v_toCold_1708_, 2);
v_hasTrace_1710_ = lean_ctor_get_uint8(v_options_1709_, sizeof(void*)*1);
if (v_hasTrace_1710_ == 0)
{
lean_object* v_fst_1711_; lean_object* v_snd_1712_; lean_object* v_fst_1713_; lean_object* v_snd_1714_; lean_object* v___x_1715_; lean_object* v_cache_1716_; lean_object* v_zetaDeltaFVarIds_1717_; lean_object* v_postponed_1718_; lean_object* v_diag_1719_; lean_object* v___x_1721_; uint8_t v_isShared_1722_; uint8_t v_isSharedCheck_1747_; 
lean_del_object(v___x_1706_);
v_fst_1711_ = lean_ctor_get(v_fst_1703_, 0);
lean_inc(v_fst_1711_);
v_snd_1712_ = lean_ctor_get(v_fst_1703_, 1);
lean_inc(v_snd_1712_);
lean_dec(v_fst_1703_);
v_fst_1713_ = lean_ctor_get(v_snd_1704_, 0);
lean_inc(v_fst_1713_);
v_snd_1714_ = lean_ctor_get(v_snd_1704_, 1);
lean_inc(v_snd_1714_);
lean_dec(v_snd_1704_);
v___x_1715_ = lean_st_ref_take(v_a_1699_);
v_cache_1716_ = lean_ctor_get(v___x_1715_, 1);
v_zetaDeltaFVarIds_1717_ = lean_ctor_get(v___x_1715_, 2);
v_postponed_1718_ = lean_ctor_get(v___x_1715_, 3);
v_diag_1719_ = lean_ctor_get(v___x_1715_, 4);
v_isSharedCheck_1747_ = !lean_is_exclusive(v___x_1715_);
if (v_isSharedCheck_1747_ == 0)
{
lean_object* v_unused_1748_; 
v_unused_1748_ = lean_ctor_get(v___x_1715_, 0);
lean_dec(v_unused_1748_);
v___x_1721_ = v___x_1715_;
v_isShared_1722_ = v_isSharedCheck_1747_;
goto v_resetjp_1720_;
}
else
{
lean_inc(v_diag_1719_);
lean_inc(v_postponed_1718_);
lean_inc(v_zetaDeltaFVarIds_1717_);
lean_inc(v_cache_1716_);
lean_dec(v___x_1715_);
v___x_1721_ = lean_box(0);
v_isShared_1722_ = v_isSharedCheck_1747_;
goto v_resetjp_1720_;
}
v_resetjp_1720_:
{
lean_object* v___x_1724_; 
if (v_isShared_1722_ == 0)
{
lean_ctor_set(v___x_1721_, 0, v_snd_1712_);
v___x_1724_ = v___x_1721_;
goto v_reusejp_1723_;
}
else
{
lean_object* v_reuseFailAlloc_1746_; 
v_reuseFailAlloc_1746_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1746_, 0, v_snd_1712_);
lean_ctor_set(v_reuseFailAlloc_1746_, 1, v_cache_1716_);
lean_ctor_set(v_reuseFailAlloc_1746_, 2, v_zetaDeltaFVarIds_1717_);
lean_ctor_set(v_reuseFailAlloc_1746_, 3, v_postponed_1718_);
lean_ctor_set(v_reuseFailAlloc_1746_, 4, v_diag_1719_);
v___x_1724_ = v_reuseFailAlloc_1746_;
goto v_reusejp_1723_;
}
v_reusejp_1723_:
{
lean_object* v___x_1725_; uint8_t v___x_1726_; lean_object* v___y_1727_; uint8_t v___y_1728_; 
v___x_1725_ = lean_st_ref_put(v_a_1699_, v___x_1724_);
v___x_1726_ = lean_unbox(v_snd_1714_);
lean_dec(v_snd_1714_);
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma(v_fst_1713_, v___x_1726_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_);
v___y_1727_ = _res.v0;
v___y_1728_ = _res.v1;
}
if (v___y_1728_ == 0)
{
lean_object* v___x_1729_; lean_object* v___y_1730_; uint8_t v___y_1731_; 
v___x_1729_ = lean_box(0);
lean_inc(v_fst_1711_);
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_fst_1711_, v___y_1727_, v_cfg_1694_, v___x_1729_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_);
v___y_1730_ = _res.v0;
v___y_1731_ = _res.v1;
}
if (v___y_1731_ == 0)
{
lean_object* v___x_1732_; 
lean_inc(v_a_1701_);
lean_inc_ref(v_a_1700_);
lean_inc(v_a_1699_);
lean_inc_ref(v_a_1698_);
lean_inc(v___y_1730_);
v___x_1732_ = lean_apply_6(v_act_1695_, v___y_1730_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_, lean_box(0));
if (lean_ptr_tag(v___x_1732_) == 0)
{
lean_dec(v___y_1730_);
lean_dec(v_fst_1711_);
lean_dec_ref(v_allowFailure_1696_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1732_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1732_);
lean_dec_ref(v___x_1732_);
return _res;
}
else
{
lean_object* v_a_1733_; uint8_t v___x_1734_; 
v_a_1733_ = lean_ctor_get(v___x_1732_, 0);
lean_inc(v_a_1733_);
v___x_1734_ = l_Lean_Exception_isInterrupt(v_a_1733_);
if (v___x_1734_ == 0)
{
uint8_t v___x_1735_; 
v___x_1735_ = l_Lean_Exception_isRuntime(v_a_1733_);
if (v___x_1735_ == 0)
{
lean_object* v___x_1736_; 
lean_dec_ref_known(v___x_1732_, 1);
lean_inc(v_a_1701_);
lean_inc_ref(v_a_1700_);
lean_inc(v_a_1699_);
lean_inc_ref(v_a_1698_);
v___x_1736_ = lean_apply_6(v_allowFailure_1696_, v_fst_1711_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_, lean_box(0));
if (lean_ptr_tag(v___x_1736_) == 0)
{
lean_object* v_a_1737_; uint8_t v___x_1738_; 
v_a_1737_ = lean_ctor_get(v___x_1736_, 0);
lean_inc(v_a_1737_);
lean_dec_ref_known(v___x_1736_, 1);
v___x_1738_ = lean_unbox(v_a_1737_);
lean_dec(v_a_1737_);
if (v___x_1738_ == 0)
{
lean_object* v___x_1739_; 
lean_dec(v___y_1730_);
v___x_1739_ = lean_obj_once(&l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1, &l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1_once, _init_l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1);
return l_Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0___redArg(v___x_1739_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_);
}
else
{
uint8_t v_tag_1742_; 
v_tag_1742_ = 0;
struct lean_results_1 _res = {v___y_1730_, v_tag_1742_};
return _res;
}
}
else
{
lean_object* v_a_1743_; uint8_t v_tag_1744_; 
lean_dec(v___y_1730_);
v_a_1743_ = lean_ctor_get(v___x_1736_, 0);
lean_inc(v_a_1743_);
lean_dec_ref_known(v___x_1736_, 1);
v_tag_1744_ = 1;
struct lean_results_1 _res = {v_a_1743_, v_tag_1744_};
return _res;
}
}
else
{
lean_dec(v___y_1730_);
lean_dec(v_fst_1711_);
lean_dec_ref(v_allowFailure_1696_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1732_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1732_);
lean_dec_ref(v___x_1732_);
return _res;
}
}
else
{
lean_dec(v_a_1733_);
lean_dec(v___y_1730_);
lean_dec(v_fst_1711_);
lean_dec_ref(v_allowFailure_1696_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1732_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1732_);
lean_dec_ref(v___x_1732_);
return _res;
}
}
}
else
{
lean_dec(v_fst_1711_);
lean_dec_ref(v_allowFailure_1696_);
lean_dec_ref(v_act_1695_);
struct lean_results_1 _res = {v___y_1730_, v___y_1731_};
return _res;
}
}
else
{
uint8_t v_tag_1745_; 
lean_dec(v_fst_1711_);
lean_dec_ref(v_allowFailure_1696_);
lean_dec_ref(v_act_1695_);
lean_dec_ref(v_cfg_1694_);
v_tag_1745_ = 1;
struct lean_results_1 _res = {v___y_1727_, v_tag_1745_};
return _res;
}
}
}
}
else
{
lean_object* v_fst_1749_; lean_object* v_snd_1750_; lean_object* v___x_1752_; uint8_t v_isShared_1753_; uint8_t v_isSharedCheck_1928_; 
v_fst_1749_ = lean_ctor_get(v_fst_1703_, 0);
v_snd_1750_ = lean_ctor_get(v_fst_1703_, 1);
v_isSharedCheck_1928_ = !lean_is_exclusive(v_fst_1703_);
if (v_isSharedCheck_1928_ == 0)
{
v___x_1752_ = v_fst_1703_;
v_isShared_1753_ = v_isSharedCheck_1928_;
goto v_resetjp_1751_;
}
else
{
lean_inc(v_snd_1750_);
lean_inc(v_fst_1749_);
lean_dec(v_fst_1703_);
v___x_1752_ = lean_box(0);
v_isShared_1753_ = v_isSharedCheck_1928_;
goto v_resetjp_1751_;
}
v_resetjp_1751_:
{
lean_object* v_fst_1754_; lean_object* v_snd_1755_; lean_object* v___x_1757_; uint8_t v_isShared_1758_; uint8_t v_isSharedCheck_1927_; 
v_fst_1754_ = lean_ctor_get(v_snd_1704_, 0);
v_snd_1755_ = lean_ctor_get(v_snd_1704_, 1);
v_isSharedCheck_1927_ = !lean_is_exclusive(v_snd_1704_);
if (v_isSharedCheck_1927_ == 0)
{
v___x_1757_ = v_snd_1704_;
v_isShared_1758_ = v_isSharedCheck_1927_;
goto v_resetjp_1756_;
}
else
{
lean_inc(v_snd_1755_);
lean_inc(v_fst_1754_);
lean_dec(v_snd_1704_);
v___x_1757_ = lean_box(0);
v_isShared_1758_ = v_isSharedCheck_1927_;
goto v_resetjp_1756_;
}
v_resetjp_1756_:
{
lean_object* v_inheritedTraceOptions_1759_; lean_object* v___f_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; uint8_t v___x_1764_; lean_object* v___y_1766_; lean_object* v___y_1767_; lean_object* v_a_1768_; lean_object* v___y_1786_; lean_object* v___y_1787_; lean_object* v_a_1788_; lean_object* v___y_1791_; lean_object* v___y_1792_; lean_object* v_a_1793_; lean_object* v___y_1796_; lean_object* v___y_1797_; lean_object* v_a_1798_; lean_object* v___y_1811_; lean_object* v___y_1812_; lean_object* v_a_1813_; lean_object* v___y_1816_; lean_object* v___y_1817_; lean_object* v_a_1818_; 
v_inheritedTraceOptions_1759_ = lean_ctor_get(v_toCold_1708_, 11);
lean_inc(v_snd_1755_);
lean_inc(v_fst_1754_);
v___f_1760_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1760_, 0, v_fst_1754_);
lean_closure_set(v___f_1760_, 1, v_snd_1755_);
v___x_1761_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__2_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_));
v___x_1762_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__4));
v___x_1763_ = lean_obj_once(&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___closed__2, &l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___closed__2_once, _init_l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___closed__2);
v___x_1764_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1759_, v_options_1709_, v___x_1763_);
if (v___x_1764_ == 0)
{
lean_object* v___x_1891_; uint8_t v___x_1892_; 
v___x_1891_ = l_Lean_trace_profiler;
v___x_1892_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__1(v_options_1709_, v___x_1891_);
if (v___x_1892_ == 0)
{
lean_object* v___x_1893_; lean_object* v_cache_1894_; lean_object* v_zetaDeltaFVarIds_1895_; lean_object* v_postponed_1896_; lean_object* v_diag_1897_; lean_object* v___x_1899_; uint8_t v_isShared_1900_; uint8_t v_isSharedCheck_1925_; 
lean_dec_ref(v___f_1760_);
lean_del_object(v___x_1757_);
lean_del_object(v___x_1752_);
lean_del_object(v___x_1706_);
v___x_1893_ = lean_st_ref_take(v_a_1699_);
v_cache_1894_ = lean_ctor_get(v___x_1893_, 1);
v_zetaDeltaFVarIds_1895_ = lean_ctor_get(v___x_1893_, 2);
v_postponed_1896_ = lean_ctor_get(v___x_1893_, 3);
v_diag_1897_ = lean_ctor_get(v___x_1893_, 4);
v_isSharedCheck_1925_ = !lean_is_exclusive(v___x_1893_);
if (v_isSharedCheck_1925_ == 0)
{
lean_object* v_unused_1926_; 
v_unused_1926_ = lean_ctor_get(v___x_1893_, 0);
lean_dec(v_unused_1926_);
v___x_1899_ = v___x_1893_;
v_isShared_1900_ = v_isSharedCheck_1925_;
goto v_resetjp_1898_;
}
else
{
lean_inc(v_diag_1897_);
lean_inc(v_postponed_1896_);
lean_inc(v_zetaDeltaFVarIds_1895_);
lean_inc(v_cache_1894_);
lean_dec(v___x_1893_);
v___x_1899_ = lean_box(0);
v_isShared_1900_ = v_isSharedCheck_1925_;
goto v_resetjp_1898_;
}
v_resetjp_1898_:
{
lean_object* v___x_1902_; 
if (v_isShared_1900_ == 0)
{
lean_ctor_set(v___x_1899_, 0, v_snd_1750_);
v___x_1902_ = v___x_1899_;
goto v_reusejp_1901_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v_snd_1750_);
lean_ctor_set(v_reuseFailAlloc_1924_, 1, v_cache_1894_);
lean_ctor_set(v_reuseFailAlloc_1924_, 2, v_zetaDeltaFVarIds_1895_);
lean_ctor_set(v_reuseFailAlloc_1924_, 3, v_postponed_1896_);
lean_ctor_set(v_reuseFailAlloc_1924_, 4, v_diag_1897_);
v___x_1902_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1901_;
}
v_reusejp_1901_:
{
lean_object* v___x_1903_; uint8_t v___x_1904_; lean_object* v___y_1905_; uint8_t v___y_1906_; 
v___x_1903_ = lean_st_ref_put(v_a_1699_, v___x_1902_);
v___x_1904_ = lean_unbox(v_snd_1755_);
lean_dec(v_snd_1755_);
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma(v_fst_1754_, v___x_1904_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_);
v___y_1905_ = _res.v0;
v___y_1906_ = _res.v1;
}
if (v___y_1906_ == 0)
{
lean_object* v___x_1907_; lean_object* v___y_1908_; uint8_t v___y_1909_; 
v___x_1907_ = lean_box(0);
lean_inc(v_fst_1749_);
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_fst_1749_, v___y_1905_, v_cfg_1694_, v___x_1907_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_);
v___y_1908_ = _res.v0;
v___y_1909_ = _res.v1;
}
if (v___y_1909_ == 0)
{
lean_object* v___x_1910_; 
lean_inc(v_a_1701_);
lean_inc_ref(v_a_1700_);
lean_inc(v_a_1699_);
lean_inc_ref(v_a_1698_);
lean_inc(v___y_1908_);
v___x_1910_ = lean_apply_6(v_act_1695_, v___y_1908_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_, lean_box(0));
if (lean_ptr_tag(v___x_1910_) == 0)
{
lean_dec(v___y_1908_);
lean_dec(v_fst_1749_);
lean_dec_ref(v_allowFailure_1696_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1910_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1910_);
lean_dec_ref(v___x_1910_);
return _res;
}
else
{
lean_object* v_a_1911_; uint8_t v___x_1912_; 
v_a_1911_ = lean_ctor_get(v___x_1910_, 0);
lean_inc(v_a_1911_);
v___x_1912_ = l_Lean_Exception_isInterrupt(v_a_1911_);
if (v___x_1912_ == 0)
{
uint8_t v___x_1913_; 
v___x_1913_ = l_Lean_Exception_isRuntime(v_a_1911_);
if (v___x_1913_ == 0)
{
lean_object* v___x_1914_; 
lean_dec_ref_known(v___x_1910_, 1);
lean_inc(v_a_1701_);
lean_inc_ref(v_a_1700_);
lean_inc(v_a_1699_);
lean_inc_ref(v_a_1698_);
v___x_1914_ = lean_apply_6(v_allowFailure_1696_, v_fst_1749_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_, lean_box(0));
if (lean_ptr_tag(v___x_1914_) == 0)
{
lean_object* v_a_1915_; uint8_t v___x_1916_; 
v_a_1915_ = lean_ctor_get(v___x_1914_, 0);
lean_inc(v_a_1915_);
lean_dec_ref_known(v___x_1914_, 1);
v___x_1916_ = lean_unbox(v_a_1915_);
lean_dec(v_a_1915_);
if (v___x_1916_ == 0)
{
lean_object* v___x_1917_; 
lean_dec(v___y_1908_);
v___x_1917_ = lean_obj_once(&l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1, &l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1_once, _init_l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1);
return l_Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0___redArg(v___x_1917_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_);
}
else
{
uint8_t v_tag_1920_; 
v_tag_1920_ = 0;
struct lean_results_1 _res = {v___y_1908_, v_tag_1920_};
return _res;
}
}
else
{
lean_object* v_a_1921_; uint8_t v_tag_1922_; 
lean_dec(v___y_1908_);
v_a_1921_ = lean_ctor_get(v___x_1914_, 0);
lean_inc(v_a_1921_);
lean_dec_ref_known(v___x_1914_, 1);
v_tag_1922_ = 1;
struct lean_results_1 _res = {v_a_1921_, v_tag_1922_};
return _res;
}
}
else
{
lean_dec(v___y_1908_);
lean_dec(v_fst_1749_);
lean_dec_ref(v_allowFailure_1696_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1910_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1910_);
lean_dec_ref(v___x_1910_);
return _res;
}
}
else
{
lean_dec(v_a_1911_);
lean_dec(v___y_1908_);
lean_dec(v_fst_1749_);
lean_dec_ref(v_allowFailure_1696_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1910_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1910_);
lean_dec_ref(v___x_1910_);
return _res;
}
}
}
else
{
lean_dec(v_fst_1749_);
lean_dec_ref(v_allowFailure_1696_);
lean_dec_ref(v_act_1695_);
struct lean_results_1 _res = {v___y_1908_, v___y_1909_};
return _res;
}
}
else
{
uint8_t v_tag_1923_; 
lean_dec(v_fst_1749_);
lean_dec_ref(v_allowFailure_1696_);
lean_dec_ref(v_act_1695_);
lean_dec_ref(v_cfg_1694_);
v_tag_1923_ = 1;
struct lean_results_1 _res = {v___y_1905_, v_tag_1923_};
return _res;
}
}
}
}
else
{
goto v___jp_1820_;
}
}
else
{
goto v___jp_1820_;
}
v___jp_1765_:
{
lean_object* v___x_1769_; double v___x_1770_; double v___x_1771_; double v___x_1772_; double v___x_1773_; double v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1778_; 
v___x_1769_ = lean_io_mono_nanos_now();
v___x_1770_ = lean_float_of_nat(v___y_1767_);
lean_dec(v___y_1767_);
v___x_1771_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1772_ = lean_float_div(v___x_1770_, v___x_1771_);
v___x_1773_ = lean_float_of_nat(v___x_1769_);
lean_dec(v___x_1769_);
v___x_1774_ = lean_float_div(v___x_1773_, v___x_1771_);
v___x_1775_ = lean_box_float(v___x_1772_);
v___x_1776_ = lean_box_float(v___x_1774_);
if (v_isShared_1758_ == 0)
{
lean_ctor_set(v___x_1757_, 1, v___x_1776_);
lean_ctor_set(v___x_1757_, 0, v___x_1775_);
v___x_1778_ = v___x_1757_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1784_; 
v_reuseFailAlloc_1784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1784_, 0, v___x_1775_);
lean_ctor_set(v_reuseFailAlloc_1784_, 1, v___x_1776_);
v___x_1778_ = v_reuseFailAlloc_1784_;
goto v_reusejp_1777_;
}
v_reusejp_1777_:
{
lean_object* v___x_1780_; 
if (v_isShared_1753_ == 0)
{
lean_ctor_set(v___x_1752_, 1, v___x_1778_);
lean_ctor_set(v___x_1752_, 0, v_a_1768_);
v___x_1780_ = v___x_1752_;
goto v_reusejp_1779_;
}
else
{
lean_object* v_reuseFailAlloc_1783_; 
v_reuseFailAlloc_1783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1783_, 0, v_a_1768_);
lean_ctor_set(v_reuseFailAlloc_1783_, 1, v___x_1778_);
v___x_1780_ = v_reuseFailAlloc_1783_;
goto v_reusejp_1779_;
}
v_reusejp_1779_:
{
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2(v___x_1761_, v_hasTrace_1710_, v___x_1762_, v_options_1709_, v___x_1764_, v___y_1766_, v___f_1760_, v___x_1780_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_);
}
}
}
v___jp_1785_:
{
lean_object* v___x_1789_; 
v___x_1789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1789_, 0, v_a_1788_);
v___y_1766_ = v___y_1786_;
v___y_1767_ = v___y_1787_;
v_a_1768_ = v___x_1789_;
goto v___jp_1765_;
}
v___jp_1790_:
{
lean_object* v___x_1794_; 
v___x_1794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1794_, 0, v_a_1793_);
v___y_1766_ = v___y_1791_;
v___y_1767_ = v___y_1792_;
v_a_1768_ = v___x_1794_;
goto v___jp_1765_;
}
v___jp_1795_:
{
lean_object* v___x_1799_; double v___x_1800_; double v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1805_; 
v___x_1799_ = lean_io_get_num_heartbeats();
v___x_1800_ = lean_float_of_nat(v___y_1797_);
lean_dec(v___y_1797_);
v___x_1801_ = lean_float_of_nat(v___x_1799_);
lean_dec(v___x_1799_);
v___x_1802_ = lean_box_float(v___x_1800_);
v___x_1803_ = lean_box_float(v___x_1801_);
if (v_isShared_1707_ == 0)
{
lean_ctor_set(v___x_1706_, 1, v___x_1803_);
lean_ctor_set(v___x_1706_, 0, v___x_1802_);
v___x_1805_ = v___x_1706_;
goto v_reusejp_1804_;
}
else
{
lean_object* v_reuseFailAlloc_1809_; 
v_reuseFailAlloc_1809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1809_, 0, v___x_1802_);
lean_ctor_set(v_reuseFailAlloc_1809_, 1, v___x_1803_);
v___x_1805_ = v_reuseFailAlloc_1809_;
goto v_reusejp_1804_;
}
v_reusejp_1804_:
{
lean_object* v___x_1806_; 
v___x_1806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1806_, 0, v_a_1798_);
lean_ctor_set(v___x_1806_, 1, v___x_1805_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2(v___x_1761_, v_hasTrace_1710_, v___x_1762_, v_options_1709_, v___x_1764_, v___y_1796_, v___f_1760_, v___x_1806_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_);
}
}
v___jp_1810_:
{
lean_object* v___x_1814_; 
v___x_1814_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1814_, 0, v_a_1813_);
v___y_1796_ = v___y_1811_;
v___y_1797_ = v___y_1812_;
v_a_1798_ = v___x_1814_;
goto v___jp_1795_;
}
v___jp_1815_:
{
lean_object* v___x_1819_; 
v___x_1819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1819_, 0, v_a_1818_);
v___y_1796_ = v___y_1816_;
v___y_1797_ = v___y_1817_;
v_a_1798_ = v___x_1819_;
goto v___jp_1795_;
}
v___jp_1820_:
{
lean_object* v___y_1821_; uint8_t v___y_1822_; lean_object* v___x_1823_; uint8_t v___x_1824_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg(v_a_1701_);
v___y_1821_ = _res.v0;
v___y_1822_ = _res.v1;
}
v___x_1823_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1824_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__1(v_options_1709_, v___x_1823_);
if (v___x_1824_ == 0)
{
lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v_cache_1827_; lean_object* v_zetaDeltaFVarIds_1828_; lean_object* v_postponed_1829_; lean_object* v_diag_1830_; lean_object* v___x_1832_; uint8_t v_isShared_1833_; uint8_t v_isSharedCheck_1856_; 
lean_del_object(v___x_1706_);
v___x_1825_ = lean_io_mono_nanos_now();
v___x_1826_ = lean_st_ref_take(v_a_1699_);
v_cache_1827_ = lean_ctor_get(v___x_1826_, 1);
v_zetaDeltaFVarIds_1828_ = lean_ctor_get(v___x_1826_, 2);
v_postponed_1829_ = lean_ctor_get(v___x_1826_, 3);
v_diag_1830_ = lean_ctor_get(v___x_1826_, 4);
v_isSharedCheck_1856_ = !lean_is_exclusive(v___x_1826_);
if (v_isSharedCheck_1856_ == 0)
{
lean_object* v_unused_1857_; 
v_unused_1857_ = lean_ctor_get(v___x_1826_, 0);
lean_dec(v_unused_1857_);
v___x_1832_ = v___x_1826_;
v_isShared_1833_ = v_isSharedCheck_1856_;
goto v_resetjp_1831_;
}
else
{
lean_inc(v_diag_1830_);
lean_inc(v_postponed_1829_);
lean_inc(v_zetaDeltaFVarIds_1828_);
lean_inc(v_cache_1827_);
lean_dec(v___x_1826_);
v___x_1832_ = lean_box(0);
v_isShared_1833_ = v_isSharedCheck_1856_;
goto v_resetjp_1831_;
}
v_resetjp_1831_:
{
lean_object* v___x_1835_; 
if (v_isShared_1833_ == 0)
{
lean_ctor_set(v___x_1832_, 0, v_snd_1750_);
v___x_1835_ = v___x_1832_;
goto v_reusejp_1834_;
}
else
{
lean_object* v_reuseFailAlloc_1855_; 
v_reuseFailAlloc_1855_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1855_, 0, v_snd_1750_);
lean_ctor_set(v_reuseFailAlloc_1855_, 1, v_cache_1827_);
lean_ctor_set(v_reuseFailAlloc_1855_, 2, v_zetaDeltaFVarIds_1828_);
lean_ctor_set(v_reuseFailAlloc_1855_, 3, v_postponed_1829_);
lean_ctor_set(v_reuseFailAlloc_1855_, 4, v_diag_1830_);
v___x_1835_ = v_reuseFailAlloc_1855_;
goto v_reusejp_1834_;
}
v_reusejp_1834_:
{
lean_object* v___x_1836_; uint8_t v___x_1837_; lean_object* v___y_1838_; uint8_t v___y_1839_; 
v___x_1836_ = lean_st_ref_put(v_a_1699_, v___x_1835_);
v___x_1837_ = lean_unbox(v_snd_1755_);
lean_dec(v_snd_1755_);
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma(v_fst_1754_, v___x_1837_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_);
v___y_1838_ = _res.v0;
v___y_1839_ = _res.v1;
}
if (v___y_1839_ == 0)
{
lean_object* v___x_1840_; lean_object* v___y_1841_; uint8_t v___y_1842_; 
v___x_1840_ = lean_box(0);
lean_inc(v_fst_1749_);
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_fst_1749_, v___y_1838_, v_cfg_1694_, v___x_1840_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_);
v___y_1841_ = _res.v0;
v___y_1842_ = _res.v1;
}
if (v___y_1842_ == 0)
{
lean_object* v___x_1843_; 
lean_inc(v_a_1701_);
lean_inc_ref(v_a_1700_);
lean_inc(v_a_1699_);
lean_inc_ref(v_a_1698_);
lean_inc(v___y_1841_);
v___x_1843_ = lean_apply_6(v_act_1695_, v___y_1841_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_, lean_box(0));
if (lean_ptr_tag(v___x_1843_) == 0)
{
lean_object* v_a_1844_; 
lean_dec(v___y_1841_);
lean_dec(v_fst_1749_);
lean_dec_ref(v_allowFailure_1696_);
v_a_1844_ = lean_ctor_get(v___x_1843_, 0);
lean_inc(v_a_1844_);
lean_dec_ref_known(v___x_1843_, 1);
v___y_1791_ = v___y_1821_;
v___y_1792_ = v___x_1825_;
v_a_1793_ = v_a_1844_;
goto v___jp_1790_;
}
else
{
lean_object* v_a_1845_; uint8_t v___x_1846_; 
v_a_1845_ = lean_ctor_get(v___x_1843_, 0);
lean_inc(v_a_1845_);
lean_dec_ref_known(v___x_1843_, 1);
v___x_1846_ = l_Lean_Exception_isInterrupt(v_a_1845_);
if (v___x_1846_ == 0)
{
uint8_t v___x_1847_; 
lean_inc(v_a_1845_);
v___x_1847_ = l_Lean_Exception_isRuntime(v_a_1845_);
if (v___x_1847_ == 0)
{
lean_object* v___x_1848_; 
lean_dec(v_a_1845_);
lean_inc(v_a_1701_);
lean_inc_ref(v_a_1700_);
lean_inc(v_a_1699_);
lean_inc_ref(v_a_1698_);
v___x_1848_ = lean_apply_6(v_allowFailure_1696_, v_fst_1749_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_, lean_box(0));
if (lean_ptr_tag(v___x_1848_) == 0)
{
lean_object* v_a_1849_; uint8_t v___x_1850_; 
v_a_1849_ = lean_ctor_get(v___x_1848_, 0);
lean_inc(v_a_1849_);
lean_dec_ref_known(v___x_1848_, 1);
v___x_1850_ = lean_unbox(v_a_1849_);
lean_dec(v_a_1849_);
if (v___x_1850_ == 0)
{
lean_object* v___x_1851_; lean_object* v___y_1852_; uint8_t v___y_1853_; 
lean_dec(v___y_1841_);
v___x_1851_ = lean_obj_once(&l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1, &l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1_once, _init_l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0___redArg(v___x_1851_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_);
v___y_1852_ = _res.v0;
v___y_1853_ = _res.v1;
}
v___y_1786_ = v___y_1821_;
v___y_1787_ = v___x_1825_;
v_a_1788_ = v___y_1852_;
goto v___jp_1785_;
}
else
{
v___y_1791_ = v___y_1821_;
v___y_1792_ = v___x_1825_;
v_a_1793_ = v___y_1841_;
goto v___jp_1790_;
}
}
else
{
lean_object* v_a_1854_; 
lean_dec(v___y_1841_);
v_a_1854_ = lean_ctor_get(v___x_1848_, 0);
lean_inc(v_a_1854_);
lean_dec_ref_known(v___x_1848_, 1);
v___y_1786_ = v___y_1821_;
v___y_1787_ = v___x_1825_;
v_a_1788_ = v_a_1854_;
goto v___jp_1785_;
}
}
else
{
lean_dec(v___y_1841_);
lean_dec(v_fst_1749_);
lean_dec_ref(v_allowFailure_1696_);
v___y_1786_ = v___y_1821_;
v___y_1787_ = v___x_1825_;
v_a_1788_ = v_a_1845_;
goto v___jp_1785_;
}
}
else
{
lean_dec(v___y_1841_);
lean_dec(v_fst_1749_);
lean_dec_ref(v_allowFailure_1696_);
v___y_1786_ = v___y_1821_;
v___y_1787_ = v___x_1825_;
v_a_1788_ = v_a_1845_;
goto v___jp_1785_;
}
}
}
else
{
lean_dec(v_fst_1749_);
lean_dec_ref(v_allowFailure_1696_);
lean_dec_ref(v_act_1695_);
v___y_1786_ = v___y_1821_;
v___y_1787_ = v___x_1825_;
v_a_1788_ = v___y_1841_;
goto v___jp_1785_;
}
}
else
{
lean_dec(v_fst_1749_);
lean_dec_ref(v_allowFailure_1696_);
lean_dec_ref(v_act_1695_);
lean_dec_ref(v_cfg_1694_);
v___y_1786_ = v___y_1821_;
v___y_1787_ = v___x_1825_;
v_a_1788_ = v___y_1838_;
goto v___jp_1785_;
}
}
}
}
else
{
lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v_cache_1860_; lean_object* v_zetaDeltaFVarIds_1861_; lean_object* v_postponed_1862_; lean_object* v_diag_1863_; lean_object* v___x_1865_; uint8_t v_isShared_1866_; uint8_t v_isSharedCheck_1889_; 
lean_del_object(v___x_1757_);
lean_del_object(v___x_1752_);
v___x_1858_ = lean_io_get_num_heartbeats();
v___x_1859_ = lean_st_ref_take(v_a_1699_);
v_cache_1860_ = lean_ctor_get(v___x_1859_, 1);
v_zetaDeltaFVarIds_1861_ = lean_ctor_get(v___x_1859_, 2);
v_postponed_1862_ = lean_ctor_get(v___x_1859_, 3);
v_diag_1863_ = lean_ctor_get(v___x_1859_, 4);
v_isSharedCheck_1889_ = !lean_is_exclusive(v___x_1859_);
if (v_isSharedCheck_1889_ == 0)
{
lean_object* v_unused_1890_; 
v_unused_1890_ = lean_ctor_get(v___x_1859_, 0);
lean_dec(v_unused_1890_);
v___x_1865_ = v___x_1859_;
v_isShared_1866_ = v_isSharedCheck_1889_;
goto v_resetjp_1864_;
}
else
{
lean_inc(v_diag_1863_);
lean_inc(v_postponed_1862_);
lean_inc(v_zetaDeltaFVarIds_1861_);
lean_inc(v_cache_1860_);
lean_dec(v___x_1859_);
v___x_1865_ = lean_box(0);
v_isShared_1866_ = v_isSharedCheck_1889_;
goto v_resetjp_1864_;
}
v_resetjp_1864_:
{
lean_object* v___x_1868_; 
if (v_isShared_1866_ == 0)
{
lean_ctor_set(v___x_1865_, 0, v_snd_1750_);
v___x_1868_ = v___x_1865_;
goto v_reusejp_1867_;
}
else
{
lean_object* v_reuseFailAlloc_1888_; 
v_reuseFailAlloc_1888_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1888_, 0, v_snd_1750_);
lean_ctor_set(v_reuseFailAlloc_1888_, 1, v_cache_1860_);
lean_ctor_set(v_reuseFailAlloc_1888_, 2, v_zetaDeltaFVarIds_1861_);
lean_ctor_set(v_reuseFailAlloc_1888_, 3, v_postponed_1862_);
lean_ctor_set(v_reuseFailAlloc_1888_, 4, v_diag_1863_);
v___x_1868_ = v_reuseFailAlloc_1888_;
goto v_reusejp_1867_;
}
v_reusejp_1867_:
{
lean_object* v___x_1869_; uint8_t v___x_1870_; lean_object* v___y_1871_; uint8_t v___y_1872_; 
v___x_1869_ = lean_st_ref_put(v_a_1699_, v___x_1868_);
v___x_1870_ = lean_unbox(v_snd_1755_);
lean_dec(v_snd_1755_);
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_mkLibrarySearchLemma(v_fst_1754_, v___x_1870_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_);
v___y_1871_ = _res.v0;
v___y_1872_ = _res.v1;
}
if (v___y_1872_ == 0)
{
lean_object* v___x_1873_; lean_object* v___y_1874_; uint8_t v___y_1875_; 
v___x_1873_ = lean_box(0);
lean_inc(v_fst_1749_);
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_fst_1749_, v___y_1871_, v_cfg_1694_, v___x_1873_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_);
v___y_1874_ = _res.v0;
v___y_1875_ = _res.v1;
}
if (v___y_1875_ == 0)
{
lean_object* v___x_1876_; 
lean_inc(v_a_1701_);
lean_inc_ref(v_a_1700_);
lean_inc(v_a_1699_);
lean_inc_ref(v_a_1698_);
lean_inc(v___y_1874_);
v___x_1876_ = lean_apply_6(v_act_1695_, v___y_1874_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_, lean_box(0));
if (lean_ptr_tag(v___x_1876_) == 0)
{
lean_object* v_a_1877_; 
lean_dec(v___y_1874_);
lean_dec(v_fst_1749_);
lean_dec_ref(v_allowFailure_1696_);
v_a_1877_ = lean_ctor_get(v___x_1876_, 0);
lean_inc(v_a_1877_);
lean_dec_ref_known(v___x_1876_, 1);
v___y_1816_ = v___y_1821_;
v___y_1817_ = v___x_1858_;
v_a_1818_ = v_a_1877_;
goto v___jp_1815_;
}
else
{
lean_object* v_a_1878_; uint8_t v___x_1879_; 
v_a_1878_ = lean_ctor_get(v___x_1876_, 0);
lean_inc(v_a_1878_);
lean_dec_ref_known(v___x_1876_, 1);
v___x_1879_ = l_Lean_Exception_isInterrupt(v_a_1878_);
if (v___x_1879_ == 0)
{
uint8_t v___x_1880_; 
lean_inc(v_a_1878_);
v___x_1880_ = l_Lean_Exception_isRuntime(v_a_1878_);
if (v___x_1880_ == 0)
{
lean_object* v___x_1881_; 
lean_dec(v_a_1878_);
lean_inc(v_a_1701_);
lean_inc_ref(v_a_1700_);
lean_inc(v_a_1699_);
lean_inc_ref(v_a_1698_);
v___x_1881_ = lean_apply_6(v_allowFailure_1696_, v_fst_1749_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_, lean_box(0));
if (lean_ptr_tag(v___x_1881_) == 0)
{
lean_object* v_a_1882_; uint8_t v___x_1883_; 
v_a_1882_ = lean_ctor_get(v___x_1881_, 0);
lean_inc(v_a_1882_);
lean_dec_ref_known(v___x_1881_, 1);
v___x_1883_ = lean_unbox(v_a_1882_);
lean_dec(v_a_1882_);
if (v___x_1883_ == 0)
{
lean_object* v___x_1884_; lean_object* v___y_1885_; uint8_t v___y_1886_; 
lean_dec(v___y_1874_);
v___x_1884_ = lean_obj_once(&l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1, &l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1_once, _init_l_Lean_Meta_LibrarySearch_solveByElim___lam__2___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_LibrarySearch_solveByElim_spec__0___redArg(v___x_1884_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_);
v___y_1885_ = _res.v0;
v___y_1886_ = _res.v1;
}
v___y_1811_ = v___y_1821_;
v___y_1812_ = v___x_1858_;
v_a_1813_ = v___y_1885_;
goto v___jp_1810_;
}
else
{
v___y_1816_ = v___y_1821_;
v___y_1817_ = v___x_1858_;
v_a_1818_ = v___y_1874_;
goto v___jp_1815_;
}
}
else
{
lean_object* v_a_1887_; 
lean_dec(v___y_1874_);
v_a_1887_ = lean_ctor_get(v___x_1881_, 0);
lean_inc(v_a_1887_);
lean_dec_ref_known(v___x_1881_, 1);
v___y_1811_ = v___y_1821_;
v___y_1812_ = v___x_1858_;
v_a_1813_ = v_a_1887_;
goto v___jp_1810_;
}
}
else
{
lean_dec(v___y_1874_);
lean_dec(v_fst_1749_);
lean_dec_ref(v_allowFailure_1696_);
v___y_1811_ = v___y_1821_;
v___y_1812_ = v___x_1858_;
v_a_1813_ = v_a_1878_;
goto v___jp_1810_;
}
}
else
{
lean_dec(v___y_1874_);
lean_dec(v_fst_1749_);
lean_dec_ref(v_allowFailure_1696_);
v___y_1811_ = v___y_1821_;
v___y_1812_ = v___x_1858_;
v_a_1813_ = v_a_1878_;
goto v___jp_1810_;
}
}
}
else
{
lean_dec(v_fst_1749_);
lean_dec_ref(v_allowFailure_1696_);
lean_dec_ref(v_act_1695_);
v___y_1811_ = v___y_1821_;
v___y_1812_ = v___x_1858_;
v_a_1813_ = v___y_1874_;
goto v___jp_1810_;
}
}
else
{
lean_dec(v_fst_1749_);
lean_dec_ref(v_allowFailure_1696_);
lean_dec_ref(v_act_1695_);
lean_dec_ref(v_cfg_1694_);
v___y_1811_ = v___y_1821_;
v___y_1812_ = v___x_1858_;
v_a_1813_ = v___y_1871_;
goto v___jp_1810_;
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___boxed(lean_object* v_cfg_1930_, lean_object* v_act_1931_, lean_object* v_allowFailure_1932_, lean_object* v_cand_1933_, lean_object* v_a_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_){
_start:
{
lean_object* v_res_1939_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma(v_cfg_1930_, v_act_1931_, v_allowFailure_1932_, v_cand_1933_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_);
v_res_1939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1939_, 0, _res.v0);
}
lean_dec(v_a_1937_);
lean_dec_ref(v_a_1936_);
lean_dec(v_a_1935_);
lean_dec_ref(v_a_1934_);
return v_res_1939_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__3(lean_object* v_00_u03b1_1940_, lean_object* v_x_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__3___redArg(v_x_1941_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1949_, lean_object* v_x_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_){
_start:
{
lean_object* v_res_1956_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__3(v_00_u03b1_1949_, v_x_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_);
v_res_1956_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1956_, 0, _res.v0);
}
lean_dec(v___y_1954_);
lean_dec_ref(v___y_1953_);
lean_dec(v___y_1952_);
lean_dec_ref(v___y_1951_);
lean_dec_ref(v_x_1950_);
return v_res_1956_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LibrarySearch_tryOnEach_spec__0(lean_object* v_act_1959_, lean_object* v_a_1960_, uint8_t v_collectAll_1961_, lean_object* v_as_1962_, size_t v_sz_1963_, size_t v_i_1964_, lean_object* v_b_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_, lean_object* v___y_1969_){
_start:
{
lean_object* v_a_1972_; uint8_t v___x_1977_; 
v___x_1977_ = lean_usize_dec_lt(v_i_1964_, v_sz_1963_);
if (v___x_1977_ == 0)
{
uint8_t v_tag_1978_; 
lean_dec_ref(v_a_1960_);
lean_dec_ref(v_act_1959_);
v_tag_1978_ = 0;
struct lean_results_1 _res = {v_b_1965_, v_tag_1978_};
return _res;
}
else
{
lean_object* v_snd_1979_; lean_object* v___x_1981_; uint8_t v_isShared_1982_; uint8_t v_isSharedCheck_2018_; 
v_snd_1979_ = lean_ctor_get(v_b_1965_, 1);
v_isSharedCheck_2018_ = !lean_is_exclusive(v_b_1965_);
if (v_isSharedCheck_2018_ == 0)
{
lean_object* v_unused_2019_; 
v_unused_2019_ = lean_ctor_get(v_b_1965_, 0);
lean_dec(v_unused_2019_);
v___x_1981_ = v_b_1965_;
v_isShared_1982_ = v_isSharedCheck_2018_;
goto v_resetjp_1980_;
}
else
{
lean_inc(v_snd_1979_);
lean_dec(v_b_1965_);
v___x_1981_ = lean_box(0);
v_isShared_1982_ = v_isSharedCheck_2018_;
goto v_resetjp_1980_;
}
v_resetjp_1980_:
{
lean_object* v___x_1983_; lean_object* v_a_1984_; lean_object* v___x_1985_; 
v___x_1983_ = lean_box(0);
v_a_1984_ = lean_array_uget_borrowed(v_as_1962_, v_i_1964_);
lean_inc_ref(v_act_1959_);
lean_inc(v___y_1969_);
lean_inc_ref(v___y_1968_);
lean_inc(v___y_1967_);
lean_inc_ref(v___y_1966_);
lean_inc(v_a_1984_);
v___x_1985_ = lean_apply_6(v_act_1959_, v_a_1984_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_, lean_box(0));
if (lean_ptr_tag(v___x_1985_) == 0)
{
lean_object* v_a_1986_; uint8_t v___x_1998_; 
v_a_1986_ = lean_ctor_get(v___x_1985_, 0);
lean_inc(v_a_1986_);
lean_dec_ref_known(v___x_1985_, 1);
v___x_1998_ = l_List_isEmpty___redArg(v_a_1986_);
if (v___x_1998_ == 0)
{
goto v___jp_1987_;
}
else
{
if (v_collectAll_1961_ == 0)
{
lean_object* v___x_1999_; lean_object* v___x_2000_; uint8_t v_tag_2001_; 
lean_dec(v_a_1986_);
lean_del_object(v___x_1981_);
lean_dec_ref(v_a_1960_);
lean_dec_ref(v_act_1959_);
v___x_1999_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LibrarySearch_tryOnEach_spec__0___closed__0));
v___x_2000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2000_, 0, v___x_1999_);
lean_ctor_set(v___x_2000_, 1, v_snd_1979_);
v_tag_2001_ = 0;
struct lean_results_1 _res = {v___x_2000_, v_tag_2001_};
return _res;
}
else
{
goto v___jp_1987_;
}
}
v___jp_1987_:
{
lean_object* v___x_1988_; lean_object* v_mctx_1989_; lean_object* v___y_1990_; uint8_t v___y_1991_; 
v___x_1988_ = lean_st_ref_get(v___y_1967_);
v_mctx_1989_ = lean_ctor_get(v___x_1988_, 0);
lean_inc_ref(v_mctx_1989_);
lean_dec(v___x_1988_);
lean_inc_ref(v_a_1960_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v_a_1960_, v___y_1967_, v___y_1969_);
v___y_1990_ = _res.v0;
v___y_1991_ = _res.v1;
}
if (v___y_1991_ == 0)
{
lean_object* v___x_1993_; 
lean_dec(v___y_1990_);
if (v_isShared_1982_ == 0)
{
lean_ctor_set(v___x_1981_, 1, v_mctx_1989_);
lean_ctor_set(v___x_1981_, 0, v_a_1986_);
v___x_1993_ = v___x_1981_;
goto v_reusejp_1992_;
}
else
{
lean_object* v_reuseFailAlloc_1996_; 
v_reuseFailAlloc_1996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1996_, 0, v_a_1986_);
lean_ctor_set(v_reuseFailAlloc_1996_, 1, v_mctx_1989_);
v___x_1993_ = v_reuseFailAlloc_1996_;
goto v_reusejp_1992_;
}
v_reusejp_1992_:
{
lean_object* v___x_1994_; lean_object* v___x_1995_; 
v___x_1994_ = lean_array_push(v_snd_1979_, v___x_1993_);
v___x_1995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1995_, 0, v___x_1983_);
lean_ctor_set(v___x_1995_, 1, v___x_1994_);
v_a_1972_ = v___x_1995_;
goto v___jp_1971_;
}
}
else
{
uint8_t v_tag_1997_; 
lean_dec_ref(v_mctx_1989_);
lean_dec(v_a_1986_);
lean_del_object(v___x_1981_);
lean_dec(v_snd_1979_);
lean_dec_ref(v_a_1960_);
lean_dec_ref(v_act_1959_);
v_tag_1997_ = 1;
struct lean_results_1 _res = {v___y_1990_, v_tag_1997_};
return _res;
}
}
}
else
{
lean_object* v_a_2002_; uint8_t v___x_2003_; 
v_a_2002_ = lean_ctor_get(v___x_1985_, 0);
lean_inc(v_a_2002_);
lean_dec_ref_known(v___x_1985_, 1);
v___x_2003_ = l_Lean_Exception_isInterrupt(v_a_2002_);
if (v___x_2003_ == 0)
{
uint8_t v___x_2004_; 
lean_inc(v_a_2002_);
v___x_2004_ = l_Lean_Exception_isRuntime(v_a_2002_);
if (v___x_2004_ == 0)
{
lean_object* v___y_2005_; uint8_t v___y_2006_; 
lean_inc_ref(v_a_1960_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v_a_1960_, v___y_1967_, v___y_1969_);
v___y_2005_ = _res.v0;
v___y_2006_ = _res.v1;
}
if (v___y_2006_ == 0)
{
uint8_t v___x_2007_; 
lean_dec(v___y_2005_);
v___x_2007_ = l_Lean_Meta_LibrarySearch_isAbortSpeculation(v_a_2002_);
lean_dec(v_a_2002_);
if (v___x_2007_ == 0)
{
lean_object* v___x_2009_; 
if (v_isShared_1982_ == 0)
{
lean_ctor_set(v___x_1981_, 0, v___x_1983_);
v___x_2009_ = v___x_1981_;
goto v_reusejp_2008_;
}
else
{
lean_object* v_reuseFailAlloc_2010_; 
v_reuseFailAlloc_2010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2010_, 0, v___x_1983_);
lean_ctor_set(v_reuseFailAlloc_2010_, 1, v_snd_1979_);
v___x_2009_ = v_reuseFailAlloc_2010_;
goto v_reusejp_2008_;
}
v_reusejp_2008_:
{
v_a_1972_ = v___x_2009_;
goto v___jp_1971_;
}
}
else
{
lean_object* v___x_2012_; 
lean_dec_ref(v_a_1960_);
lean_dec_ref(v_act_1959_);
if (v_isShared_1982_ == 0)
{
lean_ctor_set(v___x_1981_, 0, v___x_1983_);
v___x_2012_ = v___x_1981_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2014_; 
v_reuseFailAlloc_2014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2014_, 0, v___x_1983_);
lean_ctor_set(v_reuseFailAlloc_2014_, 1, v_snd_1979_);
v___x_2012_ = v_reuseFailAlloc_2014_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
uint8_t v_tag_2013_; 
v_tag_2013_ = 0;
struct lean_results_1 _res = {v___x_2012_, v_tag_2013_};
return _res;
}
}
}
else
{
uint8_t v_tag_2015_; 
lean_dec(v_a_2002_);
lean_del_object(v___x_1981_);
lean_dec(v_snd_1979_);
lean_dec_ref(v_a_1960_);
lean_dec_ref(v_act_1959_);
v_tag_2015_ = 1;
struct lean_results_1 _res = {v___y_2005_, v_tag_2015_};
return _res;
}
}
else
{
uint8_t v_tag_2016_; 
lean_del_object(v___x_1981_);
lean_dec(v_snd_1979_);
lean_dec_ref(v_a_1960_);
lean_dec_ref(v_act_1959_);
v_tag_2016_ = 1;
struct lean_results_1 _res = {v_a_2002_, v_tag_2016_};
return _res;
}
}
else
{
uint8_t v_tag_2017_; 
lean_del_object(v___x_1981_);
lean_dec(v_snd_1979_);
lean_dec_ref(v_a_1960_);
lean_dec_ref(v_act_1959_);
v_tag_2017_ = 1;
struct lean_results_1 _res = {v_a_2002_, v_tag_2017_};
return _res;
}
}
}
}
v___jp_1971_:
{
size_t v___x_1973_; size_t v___x_1974_; 
v___x_1973_ = ((size_t)1ULL);
v___x_1974_ = lean_usize_add(v_i_1964_, v___x_1973_);
v_i_1964_ = v___x_1974_;
v_b_1965_ = v_a_1972_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LibrarySearch_tryOnEach_spec__0___boxed(lean_object* v_act_2020_, lean_object* v_a_2021_, lean_object* v_collectAll_2022_, lean_object* v_as_2023_, lean_object* v_sz_2024_, lean_object* v_i_2025_, lean_object* v_b_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_){
_start:
{
uint8_t v_collectAll_boxed_2032_; size_t v_sz_boxed_2033_; size_t v_i_boxed_2034_; lean_object* v_res_2035_; 
v_collectAll_boxed_2032_ = lean_unbox(v_collectAll_2022_);
v_sz_boxed_2033_ = lean_unbox_usize(v_sz_2024_);
lean_dec(v_sz_2024_);
v_i_boxed_2034_ = lean_unbox_usize(v_i_2025_);
lean_dec(v_i_2025_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LibrarySearch_tryOnEach_spec__0(v_act_2020_, v_a_2021_, v_collectAll_boxed_2032_, v_as_2023_, v_sz_boxed_2033_, v_i_boxed_2034_, v_b_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_);
v_res_2035_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2035_, 0, _res.v0);
}
lean_dec(v___y_2030_);
lean_dec_ref(v___y_2029_);
lean_dec(v___y_2028_);
lean_dec_ref(v___y_2027_);
lean_dec_ref(v_as_2023_);
return v_res_2035_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_tryOnEach(lean_object* v_act_2041_, lean_object* v_candidates_2042_, uint8_t v_collectAll_2043_, lean_object* v_a_2044_, lean_object* v_a_2045_, lean_object* v_a_2046_, lean_object* v_a_2047_){
_start:
{
lean_object* v___y_2049_; uint8_t v___y_2050_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2045_, v_a_2047_);
v___y_2049_ = _res.v0;
v___y_2050_ = _res.v1;
}
if (v___y_2050_ == 0)
{
lean_object* v___x_2051_; size_t v_sz_2052_; size_t v___x_2053_; lean_object* v___y_2054_; uint8_t v___y_2055_; 
v___x_2051_ = ((lean_object*)(l_Lean_Meta_LibrarySearch_tryOnEach___closed__1));
v_sz_2052_ = lean_array_size(v_candidates_2042_);
v___x_2053_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LibrarySearch_tryOnEach_spec__0(v_act_2041_, v___y_2049_, v_collectAll_2043_, v_candidates_2042_, v_sz_2052_, v___x_2053_, v___x_2051_, v_a_2044_, v_a_2045_, v_a_2046_, v_a_2047_);
v___y_2054_ = _res.v0;
v___y_2055_ = _res.v1;
}
if (v___y_2055_ == 0)
{
lean_object* v_fst_2056_; 
v_fst_2056_ = lean_ctor_get(v___y_2054_, 0);
if (!lean_is_scalar(v_fst_2056_))
{
lean_object* v_val_2060_; uint8_t v_tag_2061_; 
lean_inc_ref(v_fst_2056_);
lean_dec(v___y_2054_);
v_val_2060_ = lean_ctor_get(v_fst_2056_, 0);
lean_inc(v_val_2060_);
lean_dec_ref_known(v_fst_2056_, 1);
v_tag_2061_ = 0;
struct lean_results_1 _res = {v_val_2060_, v_tag_2061_};
return _res;
}
else
{
lean_object* v_snd_2057_; lean_object* v___x_2058_; uint8_t v_tag_2059_; 
v_snd_2057_ = lean_ctor_get(v___y_2054_, 1);
lean_inc(v_snd_2057_);
lean_dec(v___y_2054_);
v___x_2058_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2058_, 0, v_snd_2057_);
v_tag_2059_ = 0;
struct lean_results_1 _res = {v___x_2058_, v_tag_2059_};
return _res;
}
}
else
{
uint8_t v_tag_2062_; 
v_tag_2062_ = 1;
struct lean_results_1 _res = {v___y_2054_, v_tag_2062_};
return _res;
}
}
else
{
uint8_t v_tag_2063_; 
lean_dec_ref(v_act_2041_);
v_tag_2063_ = 1;
struct lean_results_1 _res = {v___y_2049_, v_tag_2063_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_tryOnEach___boxed(lean_object* v_act_2064_, lean_object* v_candidates_2065_, lean_object* v_collectAll_2066_, lean_object* v_a_2067_, lean_object* v_a_2068_, lean_object* v_a_2069_, lean_object* v_a_2070_, lean_object* v_a_2071_){
_start:
{
uint8_t v_collectAll_boxed_2072_; lean_object* v_res_2073_; 
v_collectAll_boxed_2072_ = lean_unbox(v_collectAll_2066_);
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_tryOnEach(v_act_2064_, v_candidates_2065_, v_collectAll_boxed_2072_, v_a_2067_, v_a_2068_, v_a_2069_, v_a_2070_);
v_res_2073_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2073_, 0, _res.v0);
}
lean_dec(v_a_2070_);
lean_dec_ref(v_a_2069_);
lean_dec(v_a_2068_);
lean_dec_ref(v_a_2067_);
lean_dec_ref(v_candidates_2065_);
return v_res_2073_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_abortSpeculation___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__0___redArg(){
_start:
{
lean_object* v___x_2075_; uint8_t v_tag_2076_; 
v___x_2075_ = lean_obj_once(&l_Lean_Meta_LibrarySearch_abortSpeculation___redArg___closed__0, &l_Lean_Meta_LibrarySearch_abortSpeculation___redArg___closed__0_once, _init_l_Lean_Meta_LibrarySearch_abortSpeculation___redArg___closed__0);
v_tag_2076_ = 1;
struct lean_results_1 _res = {v___x_2075_, v_tag_2076_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_abortSpeculation___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__0___redArg___boxed(lean_object* v___y_2077_){
_start:
{
lean_object* v_res_2078_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_abortSpeculation___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__0___redArg();
v_res_2078_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2078_, 0, _res.v0);
}
return v_res_2078_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_abortSpeculation___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__0(lean_object* v_00_u03b1_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_){
_start:
{
return l_Lean_Meta_LibrarySearch_abortSpeculation___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_abortSpeculation___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__0___boxed(lean_object* v_00_u03b1_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_){
_start:
{
lean_object* v_res_2093_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_abortSpeculation___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__0(v_00_u03b1_2087_, v___y_2088_, v___y_2089_, v___y_2090_, v___y_2091_);
v_res_2093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2093_, 0, _res.v0);
}
lean_dec(v___y_2091_);
lean_dec_ref(v___y_2090_);
lean_dec(v___y_2089_);
lean_dec_ref(v___y_2088_);
return v_res_2093_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__3___redArg(lean_object* v_category_2094_, lean_object* v_opts_2095_, lean_object* v_act_2096_, lean_object* v_decl_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_){
_start:
{
lean_object* v___x_2103_; 
lean_inc(v___y_2101_);
lean_inc_ref(v___y_2100_);
lean_inc(v___y_2099_);
lean_inc_ref(v___y_2098_);
v___x_2103_ = lean_apply_4(v_act_2096_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_);
return l_Lean_profileitIOUnsafe___redArg(v_category_2094_, v_opts_2095_, v___x_2103_, v_decl_2097_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__3___redArg___boxed(lean_object* v_category_2106_, lean_object* v_opts_2107_, lean_object* v_act_2108_, lean_object* v_decl_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_){
_start:
{
lean_object* v_res_2115_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__3___redArg(v_category_2106_, v_opts_2107_, v_act_2108_, v_decl_2109_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_);
v_res_2115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2115_, 0, _res.v0);
}
lean_dec(v___y_2113_);
lean_dec_ref(v___y_2112_);
lean_dec(v___y_2111_);
lean_dec_ref(v___y_2110_);
lean_dec_ref(v_opts_2107_);
lean_dec_ref(v_category_2106_);
return v_res_2115_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__3(lean_object* v_00_u03b1_2116_, lean_object* v_category_2117_, lean_object* v_opts_2118_, lean_object* v_act_2119_, lean_object* v_decl_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_, lean_object* v___y_2123_, lean_object* v___y_2124_){
_start:
{
return l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__3___redArg(v_category_2117_, v_opts_2118_, v_act_2119_, v_decl_2120_, v___y_2121_, v___y_2122_, v___y_2123_, v___y_2124_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__3___boxed(lean_object* v_00_u03b1_2128_, lean_object* v_category_2129_, lean_object* v_opts_2130_, lean_object* v_act_2131_, lean_object* v_decl_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_){
_start:
{
lean_object* v_res_2138_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__3(v_00_u03b1_2128_, v_category_2129_, v_opts_2130_, v_act_2131_, v_decl_2132_, v___y_2133_, v___y_2134_, v___y_2135_, v___y_2136_);
v_res_2138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2138_, 0, _res.v0);
}
lean_dec(v___y_2136_);
lean_dec_ref(v___y_2135_);
lean_dec(v___y_2134_);
lean_dec_ref(v___y_2133_);
lean_dec_ref(v_opts_2130_);
lean_dec_ref(v_category_2129_);
return v_res_2138_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__0(lean_object* v_a_2139_, lean_object* v___x_2140_, lean_object* v_tactic_2141_, lean_object* v_allowFailure_2142_, lean_object* v_cand_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_){
_start:
{
lean_object* v___x_2149_; 
lean_inc(v___y_2147_);
lean_inc_ref(v___y_2146_);
lean_inc(v___y_2145_);
lean_inc_ref(v___y_2144_);
v___x_2149_ = lean_apply_5(v_a_2139_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_, lean_box(0));
if (lean_ptr_tag(v___x_2149_) == 0)
{
lean_object* v_a_2150_; uint8_t v___x_2151_; 
v_a_2150_ = lean_ctor_get(v___x_2149_, 0);
lean_inc(v_a_2150_);
lean_dec_ref_known(v___x_2149_, 1);
v___x_2151_ = lean_unbox(v_a_2150_);
lean_dec(v_a_2150_);
if (v___x_2151_ == 0)
{
return l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma(v___x_2140_, v_tactic_2141_, v_allowFailure_2142_, v_cand_2143_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_);
}
else
{
lean_object* v___y_2154_; uint8_t v___y_2155_; uint8_t v_tag_2156_; 
lean_dec_ref(v_cand_2143_);
lean_dec_ref(v_allowFailure_2142_);
lean_dec_ref(v_tactic_2141_);
lean_dec_ref(v___x_2140_);
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_abortSpeculation___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__0___redArg();
v___y_2154_ = _res.v0;
v___y_2155_ = _res.v1;
}
v_tag_2156_ = 1;
struct lean_results_1 _res = {v___y_2154_, v_tag_2156_};
return _res;
}
}
else
{
lean_object* v_a_2157_; uint8_t v_tag_2158_; 
lean_dec_ref(v_cand_2143_);
lean_dec_ref(v_allowFailure_2142_);
lean_dec_ref(v_tactic_2141_);
lean_dec_ref(v___x_2140_);
v_a_2157_ = lean_ctor_get(v___x_2149_, 0);
lean_inc(v_a_2157_);
lean_dec_ref_known(v___x_2149_, 1);
v_tag_2158_ = 1;
struct lean_results_1 _res = {v_a_2157_, v_tag_2158_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__0___boxed(lean_object* v_a_2159_, lean_object* v___x_2160_, lean_object* v_tactic_2161_, lean_object* v_allowFailure_2162_, lean_object* v_cand_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_){
_start:
{
lean_object* v_res_2169_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__0(v_a_2159_, v___x_2160_, v_tactic_2161_, v_allowFailure_2162_, v_cand_2163_, v___y_2164_, v___y_2165_, v___y_2166_, v___y_2167_);
v_res_2169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2169_, 0, _res.v0);
}
lean_dec(v___y_2167_);
lean_dec_ref(v___y_2166_);
lean_dec(v___y_2165_);
lean_dec_ref(v___y_2164_);
return v_res_2169_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__2(lean_object* v_as_2170_, size_t v_i_2171_, size_t v_stop_2172_){
_start:
{
uint8_t v___x_2173_; 
v___x_2173_ = lean_usize_dec_eq(v_i_2171_, v_stop_2172_);
if (v___x_2173_ == 0)
{
lean_object* v___x_2174_; lean_object* v_fst_2175_; uint8_t v___x_2176_; 
v___x_2174_ = lean_array_uget_borrowed(v_as_2170_, v_i_2171_);
v_fst_2175_ = lean_ctor_get(v___x_2174_, 0);
v___x_2176_ = l_List_isEmpty___redArg(v_fst_2175_);
if (v___x_2176_ == 0)
{
size_t v___x_2177_; size_t v___x_2178_; 
v___x_2177_ = ((size_t)1ULL);
v___x_2178_ = lean_usize_add(v_i_2171_, v___x_2177_);
v_i_2171_ = v___x_2178_;
goto _start;
}
else
{
return v___x_2176_;
}
}
else
{
uint8_t v___x_2180_; 
v___x_2180_ = 0;
return v___x_2180_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__2___boxed(lean_object* v_as_2181_, lean_object* v_i_2182_, lean_object* v_stop_2183_){
_start:
{
size_t v_i_boxed_2184_; size_t v_stop_boxed_2185_; uint8_t v_res_2186_; lean_object* v_r_2187_; 
v_i_boxed_2184_ = lean_unbox_usize(v_i_2182_);
lean_dec(v_i_2182_);
v_stop_boxed_2185_ = lean_unbox_usize(v_stop_2183_);
lean_dec(v_stop_2183_);
v_res_2186_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__2(v_as_2181_, v_i_boxed_2184_, v_stop_boxed_2185_);
lean_dec_ref(v_as_2181_);
v_r_2187_ = lean_box(v_res_2186_);
return v_r_2187_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__1(lean_object* v_goal_2188_, lean_object* v___x_2189_, size_t v_sz_2190_, size_t v_i_2191_, lean_object* v_bs_2192_){
_start:
{
uint8_t v___x_2193_; 
v___x_2193_ = lean_usize_dec_lt(v_i_2191_, v_sz_2190_);
if (v___x_2193_ == 0)
{
lean_dec_ref(v___x_2189_);
lean_dec(v_goal_2188_);
return v_bs_2192_;
}
else
{
lean_object* v_v_2194_; lean_object* v___x_2195_; lean_object* v_bs_x27_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; size_t v___x_2199_; size_t v___x_2200_; lean_object* v___x_2201_; 
v_v_2194_ = lean_array_uget(v_bs_2192_, v_i_2191_);
v___x_2195_ = lean_unsigned_to_nat(0u);
v_bs_x27_2196_ = lean_array_uset(v_bs_2192_, v_i_2191_, v___x_2195_);
lean_inc_ref(v___x_2189_);
lean_inc(v_goal_2188_);
v___x_2197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2197_, 0, v_goal_2188_);
lean_ctor_set(v___x_2197_, 1, v___x_2189_);
v___x_2198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2198_, 0, v___x_2197_);
lean_ctor_set(v___x_2198_, 1, v_v_2194_);
v___x_2199_ = ((size_t)1ULL);
v___x_2200_ = lean_usize_add(v_i_2191_, v___x_2199_);
v___x_2201_ = lean_array_uset(v_bs_x27_2196_, v_i_2191_, v___x_2198_);
v_i_2191_ = v___x_2200_;
v_bs_2192_ = v___x_2201_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__1___boxed(lean_object* v_goal_2203_, lean_object* v___x_2204_, lean_object* v_sz_2205_, lean_object* v_i_2206_, lean_object* v_bs_2207_){
_start:
{
size_t v_sz_boxed_2208_; size_t v_i_boxed_2209_; lean_object* v_res_2210_; 
v_sz_boxed_2208_ = lean_unbox_usize(v_sz_2205_);
lean_dec(v_sz_2205_);
v_i_boxed_2209_ = lean_unbox_usize(v_i_2206_);
lean_dec(v_i_2206_);
v_res_2210_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__1(v_goal_2203_, v___x_2204_, v_sz_boxed_2208_, v_i_boxed_2209_, v_bs_2207_);
return v_res_2210_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__1(lean_object* v_leavePercentHeartbeats_2212_, lean_object* v___x_2213_, lean_object* v_tactic_2214_, lean_object* v_allowFailure_2215_, lean_object* v_goal_2216_, uint8_t v_collectAll_2217_, uint8_t v_includeStar_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_){
_start:
{
lean_object* v___y_2227_; uint8_t v___y_2228_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_mkHeartbeatCheck___redArg(v_leavePercentHeartbeats_2212_, v___y_2221_);
v___y_2227_ = _res.v0;
v___y_2228_ = _res.v1;
}
if (v___y_2228_ == 0)
{
lean_object* v___f_2229_; lean_object* v___x_2230_; lean_object* v___y_2231_; uint8_t v___y_2232_; 
v___f_2229_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__0___boxed), 10, 4);
lean_closure_set(v___f_2229_, 0, v___y_2227_);
lean_closure_set(v___f_2229_, 1, v___x_2213_);
lean_closure_set(v___f_2229_, 2, v_tactic_2214_);
lean_closure_set(v___f_2229_, 3, v_allowFailure_2215_);
v___x_2230_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__1___closed__0));
lean_inc(v_goal_2216_);
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_librarySearchSymm(v___x_2230_, v_goal_2216_, v___y_2219_, v___y_2220_, v___y_2221_, v___y_2222_);
v___y_2231_ = _res.v0;
v___y_2232_ = _res.v1;
}
if (v___y_2232_ == 0)
{
lean_object* v___y_2233_; uint8_t v___y_2234_; 
lean_inc_ref(v___f_2229_);
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_tryOnEach(v___f_2229_, v___y_2231_, v_collectAll_2217_, v___y_2219_, v___y_2220_, v___y_2221_, v___y_2222_);
v___y_2233_ = _res.v0;
v___y_2234_ = _res.v1;
}
lean_dec(v___y_2231_);
if (v___y_2234_ == 0)
{
if (!lean_is_scalar(v___y_2233_))
{
lean_object* v_val_2235_; lean_object* v___x_2265_; lean_object* v___x_2266_; uint8_t v___x_2267_; 
v_val_2235_ = lean_ctor_get(v___y_2233_, 0);
v___x_2265_ = lean_unsigned_to_nat(0u);
v___x_2266_ = lean_array_get_size(v_val_2235_);
v___x_2267_ = lean_nat_dec_lt(v___x_2265_, v___x_2266_);
if (v___x_2267_ == 0)
{
goto v___jp_2261_;
}
else
{
if (v___x_2267_ == 0)
{
goto v___jp_2261_;
}
else
{
size_t v___x_2268_; size_t v___x_2269_; uint8_t v___x_2270_; 
v___x_2268_ = ((size_t)0ULL);
v___x_2269_ = lean_usize_of_nat(v___x_2266_);
v___x_2270_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__2(v_val_2235_, v___x_2268_, v___x_2269_);
if (v___x_2270_ == 0)
{
goto v___jp_2261_;
}
else
{
lean_dec_ref(v___f_2229_);
lean_dec(v_goal_2216_);
struct lean_results_1 _res = {v___y_2233_, v___y_2234_};
return _res;
}
}
}
v___jp_2236_:
{
if (v_includeStar_2218_ == 0)
{
lean_dec_ref(v___f_2229_);
lean_dec(v_goal_2216_);
struct lean_results_1 _res = {v___y_2233_, v___y_2234_};
return _res;
}
else
{
lean_object* v___y_2237_; uint8_t v___y_2238_; 
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_getStarLemmas(v___y_2219_, v___y_2220_, v___y_2221_, v___y_2222_);
v___y_2237_ = _res.v0;
v___y_2238_ = _res.v1;
}
if (v___y_2238_ == 0)
{
lean_object* v___x_2239_; lean_object* v___x_2240_; uint8_t v___x_2241_; 
v___x_2239_ = lean_array_get_size(v___y_2237_);
v___x_2240_ = lean_unsigned_to_nat(0u);
v___x_2241_ = lean_nat_dec_eq(v___x_2239_, v___x_2240_);
if (v___x_2241_ == 0)
{
lean_object* v___x_2242_; lean_object* v_mctx_2243_; size_t v_sz_2244_; size_t v___x_2245_; lean_object* v___x_2246_; lean_object* v___y_2247_; uint8_t v___y_2248_; 
lean_inc(v_val_2235_);
lean_dec_ref_known(v___y_2233_, 1);
v___x_2242_ = lean_st_ref_get(v___y_2220_);
v_mctx_2243_ = lean_ctor_get(v___x_2242_, 0);
lean_inc_ref(v_mctx_2243_);
lean_dec(v___x_2242_);
v_sz_2244_ = lean_array_size(v___y_2237_);
v___x_2245_ = ((size_t)0ULL);
v___x_2246_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__1(v_goal_2216_, v_mctx_2243_, v_sz_2244_, v___x_2245_, v___y_2237_);
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_tryOnEach(v___f_2229_, v___x_2246_, v_collectAll_2217_, v___y_2219_, v___y_2220_, v___y_2221_, v___y_2222_);
v___y_2247_ = _res.v0;
v___y_2248_ = _res.v1;
}
lean_dec_ref(v___x_2246_);
if (v___y_2248_ == 0)
{
if (!lean_is_scalar(v___y_2247_))
{
lean_object* v_val_2249_; lean_object* v___x_2251_; uint8_t v_isShared_2252_; uint8_t v_isSharedCheck_2258_; 
v_val_2249_ = lean_ctor_get(v___y_2247_, 0);
v_isSharedCheck_2258_ = !lean_is_exclusive(v___y_2247_);
if (v_isSharedCheck_2258_ == 0)
{
v___x_2251_ = v___y_2247_;
v_isShared_2252_ = v_isSharedCheck_2258_;
goto v_resetjp_2250_;
}
else
{
lean_inc(v_val_2249_);
lean_dec(v___y_2247_);
v___x_2251_ = lean_box(0);
v_isShared_2252_ = v_isSharedCheck_2258_;
goto v_resetjp_2250_;
}
v_resetjp_2250_:
{
lean_object* v___x_2253_; lean_object* v___x_2255_; 
v___x_2253_ = l_Array_append___redArg(v_val_2235_, v_val_2249_);
lean_dec(v_val_2249_);
if (v_isShared_2252_ == 0)
{
lean_ctor_set(v___x_2251_, 0, v___x_2253_);
v___x_2255_ = v___x_2251_;
goto v_reusejp_2254_;
}
else
{
lean_object* v_reuseFailAlloc_2257_; 
v_reuseFailAlloc_2257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2257_, 0, v___x_2253_);
v___x_2255_ = v_reuseFailAlloc_2257_;
goto v_reusejp_2254_;
}
v_reusejp_2254_:
{
uint8_t v_tag_2256_; 
v_tag_2256_ = 0;
struct lean_results_1 _res = {v___x_2255_, v_tag_2256_};
return _res;
}
}
}
else
{
lean_dec(v_val_2235_);
goto v___jp_2224_;
}
}
else
{
lean_dec(v_val_2235_);
struct lean_results_1 _res = {v___y_2247_, v___y_2248_};
return _res;
}
}
else
{
uint8_t v_tag_2259_; 
lean_dec(v___y_2237_);
lean_dec_ref(v___f_2229_);
lean_dec(v_goal_2216_);
v_tag_2259_ = 0;
struct lean_results_1 _res = {v___y_2233_, v_tag_2259_};
return _res;
}
}
else
{
uint8_t v_tag_2260_; 
lean_dec_ref_known(v___y_2233_, 1);
lean_dec_ref(v___f_2229_);
lean_dec(v_goal_2216_);
v_tag_2260_ = 1;
struct lean_results_1 _res = {v___y_2237_, v_tag_2260_};
return _res;
}
}
}
v___jp_2261_:
{
if (v_collectAll_2217_ == 0)
{
lean_object* v___x_2262_; lean_object* v___x_2263_; uint8_t v___x_2264_; 
v___x_2262_ = lean_array_get_size(v_val_2235_);
v___x_2263_ = lean_unsigned_to_nat(0u);
v___x_2264_ = lean_nat_dec_eq(v___x_2262_, v___x_2263_);
if (v___x_2264_ == 0)
{
lean_dec_ref(v___f_2229_);
lean_dec(v_goal_2216_);
struct lean_results_1 _res = {v___y_2233_, v___y_2234_};
return _res;
}
else
{
goto v___jp_2236_;
}
}
else
{
goto v___jp_2236_;
}
}
}
else
{
lean_dec_ref(v___f_2229_);
lean_dec(v_goal_2216_);
goto v___jp_2224_;
}
}
else
{
lean_dec_ref(v___f_2229_);
lean_dec(v_goal_2216_);
struct lean_results_1 _res = {v___y_2233_, v___y_2234_};
return _res;
}
}
else
{
uint8_t v_tag_2271_; 
lean_dec_ref(v___f_2229_);
lean_dec(v_goal_2216_);
v_tag_2271_ = 1;
struct lean_results_1 _res = {v___y_2231_, v_tag_2271_};
return _res;
}
}
else
{
uint8_t v_tag_2272_; 
lean_dec(v_goal_2216_);
lean_dec_ref(v_allowFailure_2215_);
lean_dec_ref(v_tactic_2214_);
lean_dec_ref(v___x_2213_);
v_tag_2272_ = 1;
struct lean_results_1 _res = {v___y_2227_, v_tag_2272_};
return _res;
}
v___jp_2224_:
{
lean_object* v___x_2225_; uint8_t v_tag_2226_; 
v___x_2225_ = lean_box(0);
v_tag_2226_ = 0;
struct lean_results_1 _res = {v___x_2225_, v_tag_2226_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__1___boxed(lean_object* v_leavePercentHeartbeats_2273_, lean_object* v___x_2274_, lean_object* v_tactic_2275_, lean_object* v_allowFailure_2276_, lean_object* v_goal_2277_, lean_object* v_collectAll_2278_, lean_object* v_includeStar_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_){
_start:
{
uint8_t v_collectAll_boxed_2285_; uint8_t v_includeStar_boxed_2286_; lean_object* v_res_2287_; 
v_collectAll_boxed_2285_ = lean_unbox(v_collectAll_2278_);
v_includeStar_boxed_2286_ = lean_unbox(v_includeStar_2279_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__1(v_leavePercentHeartbeats_2273_, v___x_2274_, v_tactic_2275_, v_allowFailure_2276_, v_goal_2277_, v_collectAll_boxed_2285_, v_includeStar_boxed_2286_, v___y_2280_, v___y_2281_, v___y_2282_, v___y_2283_);
v_res_2287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2287_, 0, _res.v0);
}
lean_dec(v___y_2283_);
lean_dec_ref(v___y_2282_);
lean_dec(v___y_2281_);
lean_dec_ref(v___y_2280_);
lean_dec(v_leavePercentHeartbeats_2273_);
return v_res_2287_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__2(lean_object* v_goal_2288_, lean_object* v_x_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_){
_start:
{
lean_object* v___y_2295_; uint8_t v___y_2296_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_goal_2288_, v___y_2290_, v___y_2291_, v___y_2292_, v___y_2293_);
v___y_2295_ = _res.v0;
v___y_2296_ = _res.v1;
}
if (v___y_2296_ == 0)
{
lean_object* v___x_2297_; uint8_t v_tag_2298_; 
v___x_2297_ = l_Lean_MessageData_ofExpr(v___y_2295_);
v_tag_2298_ = 0;
struct lean_results_1 _res = {v___x_2297_, v_tag_2298_};
return _res;
}
else
{
uint8_t v_tag_2299_; 
v_tag_2299_ = 1;
struct lean_results_1 _res = {v___y_2295_, v_tag_2299_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__2___boxed(lean_object* v_goal_2300_, lean_object* v_x_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_){
_start:
{
lean_object* v_res_2307_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__2(v_goal_2300_, v_x_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_);
v_res_2307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2307_, 0, _res.v0);
}
lean_dec(v___y_2305_);
lean_dec_ref(v___y_2304_);
lean_dec(v___y_2303_);
lean_dec_ref(v___y_2302_);
lean_dec_ref(v_x_2301_);
return v_res_2307_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__4_spec__4(lean_object* v_e_2308_){
_start:
{
if (lean_ptr_tag(v_e_2308_) == 0)
{
uint8_t v___x_2309_; 
v___x_2309_ = 2;
return v___x_2309_;
}
else
{
lean_object* v_a_2310_; 
v_a_2310_ = lean_ctor_get(v_e_2308_, 0);
if (!lean_is_scalar(v_a_2310_))
{
uint8_t v___x_2312_; 
v___x_2312_ = 0;
return v___x_2312_;
}
else
{
uint8_t v___x_2311_; 
v___x_2311_ = 1;
return v___x_2311_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__4_spec__4___boxed(lean_object* v_e_2313_){
_start:
{
uint8_t v_res_2314_; lean_object* v_r_2315_; 
v_res_2314_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__4_spec__4(v_e_2313_);
lean_dec_ref(v_e_2313_);
v_r_2315_ = lean_box(v_res_2314_);
return v_r_2315_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__4(lean_object* v_cls_2316_, uint8_t v_collapsed_2317_, lean_object* v_tag_2318_, lean_object* v_opts_2319_, uint8_t v_clsEnabled_2320_, lean_object* v_oldTraces_2321_, lean_object* v_msg_2322_, lean_object* v_resStartStop_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_){
_start:
{
lean_object* v_fst_2329_; lean_object* v_snd_2330_; lean_object* v___y_2332_; lean_object* v___y_2333_; lean_object* v_data_2334_; lean_object* v_fst_2340_; lean_object* v_snd_2341_; lean_object* v___x_2342_; uint8_t v___x_2343_; lean_object* v___y_2345_; lean_object* v_a_2346_; uint8_t v___y_2361_; double v___y_2394_; 
v_fst_2329_ = lean_ctor_get(v_resStartStop_2323_, 0);
lean_inc(v_fst_2329_);
v_snd_2330_ = lean_ctor_get(v_resStartStop_2323_, 1);
lean_inc(v_snd_2330_);
lean_dec_ref(v_resStartStop_2323_);
v_fst_2340_ = lean_ctor_get(v_snd_2330_, 0);
lean_inc(v_fst_2340_);
v_snd_2341_ = lean_ctor_get(v_snd_2330_, 1);
lean_inc(v_snd_2341_);
lean_dec(v_snd_2330_);
v___x_2342_ = l_Lean_trace_profiler;
v___x_2343_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__1(v_opts_2319_, v___x_2342_);
if (v___x_2343_ == 0)
{
v___y_2361_ = v___x_2343_;
goto v___jp_2360_;
}
else
{
lean_object* v___x_2399_; uint8_t v___x_2400_; 
v___x_2399_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2400_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__1(v_opts_2319_, v___x_2399_);
if (v___x_2400_ == 0)
{
lean_object* v___x_2401_; lean_object* v___x_2402_; double v___x_2403_; double v___x_2404_; double v___x_2405_; 
v___x_2401_ = l_Lean_trace_profiler_threshold;
v___x_2402_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__5(v_opts_2319_, v___x_2401_);
v___x_2403_ = lean_float_of_nat(v___x_2402_);
lean_dec(v___x_2402_);
v___x_2404_ = lean_float_of_bits(4652007308841189376ULL);
v___x_2405_ = lean_float_div(v___x_2403_, v___x_2404_);
v___y_2394_ = v___x_2405_;
goto v___jp_2393_;
}
else
{
lean_object* v___x_2406_; lean_object* v___x_2407_; double v___x_2408_; 
v___x_2406_ = l_Lean_trace_profiler_threshold;
v___x_2407_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__5(v_opts_2319_, v___x_2406_);
v___x_2408_ = lean_float_of_nat(v___x_2407_);
lean_dec(v___x_2407_);
v___y_2394_ = v___x_2408_;
goto v___jp_2393_;
}
}
v___jp_2331_:
{
lean_object* v___y_2335_; uint8_t v___y_2336_; 
lean_inc(v___y_2333_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__2(v_oldTraces_2321_, v_data_2334_, v___y_2333_, v___y_2332_, v___y_2324_, v___y_2325_, v___y_2326_, v___y_2327_);
v___y_2335_ = _res.v0;
v___y_2336_ = _res.v1;
}
if (v___y_2336_ == 0)
{
lean_object* v___y_2337_; uint8_t v___y_2338_; 
lean_dec(v___y_2335_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__3___redArg(v_fst_2329_);
v___y_2337_ = _res.v0;
v___y_2338_ = _res.v1;
}
lean_dec(v_fst_2329_);
struct lean_results_1 _res = {v___y_2337_, v___y_2338_};
return _res;
}
else
{
uint8_t v_tag_2339_; 
lean_dec(v_fst_2329_);
v_tag_2339_ = 1;
struct lean_results_1 _res = {v___y_2335_, v_tag_2339_};
return _res;
}
}
v___jp_2344_:
{
uint8_t v_result_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; double v___x_2350_; lean_object* v_data_2351_; 
v_result_2347_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__4_spec__4(v_fst_2329_);
v___x_2348_ = lean_box(v_result_2347_);
v___x_2349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2349_, 0, v___x_2348_);
v___x_2350_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_2318_);
lean_inc_ref(v___x_2349_);
lean_inc(v_cls_2316_);
v_data_2351_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2351_, 0, v_cls_2316_);
lean_ctor_set(v_data_2351_, 1, v___x_2349_);
lean_ctor_set(v_data_2351_, 2, v_tag_2318_);
lean_ctor_set_float(v_data_2351_, sizeof(void*)*3, v___x_2350_);
lean_ctor_set_float(v_data_2351_, sizeof(void*)*3 + 8, v___x_2350_);
lean_ctor_set_uint8(v_data_2351_, sizeof(void*)*3 + 16, v_collapsed_2317_);
if (v___x_2343_ == 0)
{
lean_dec_ref_known(v___x_2349_, 1);
lean_dec(v_snd_2341_);
lean_dec(v_fst_2340_);
lean_dec_ref(v_tag_2318_);
lean_dec(v_cls_2316_);
v___y_2332_ = v_a_2346_;
v___y_2333_ = v___y_2345_;
v_data_2334_ = v_data_2351_;
goto v___jp_2331_;
}
else
{
lean_object* v_data_2352_; double v___x_2353_; double v___x_2354_; 
lean_dec_ref_known(v_data_2351_, 3);
v_data_2352_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2352_, 0, v_cls_2316_);
lean_ctor_set(v_data_2352_, 1, v___x_2349_);
lean_ctor_set(v_data_2352_, 2, v_tag_2318_);
v___x_2353_ = lean_unbox_float(v_fst_2340_);
lean_dec(v_fst_2340_);
lean_ctor_set_float(v_data_2352_, sizeof(void*)*3, v___x_2353_);
v___x_2354_ = lean_unbox_float(v_snd_2341_);
lean_dec(v_snd_2341_);
lean_ctor_set_float(v_data_2352_, sizeof(void*)*3 + 8, v___x_2354_);
lean_ctor_set_uint8(v_data_2352_, sizeof(void*)*3 + 16, v_collapsed_2317_);
v___y_2332_ = v_a_2346_;
v___y_2333_ = v___y_2345_;
v_data_2334_ = v_data_2352_;
goto v___jp_2331_;
}
}
v___jp_2355_:
{
lean_object* v_ref_2356_; lean_object* v___x_2357_; 
v_ref_2356_ = lean_ctor_get(v___y_2326_, 2);
lean_inc(v___y_2327_);
lean_inc_ref(v___y_2326_);
lean_inc(v___y_2325_);
lean_inc_ref(v___y_2324_);
lean_inc(v_fst_2329_);
v___x_2357_ = lean_apply_6(v_msg_2322_, v_fst_2329_, v___y_2324_, v___y_2325_, v___y_2326_, v___y_2327_, lean_box(0));
if (lean_ptr_tag(v___x_2357_) == 0)
{
lean_object* v_a_2358_; 
v_a_2358_ = lean_ctor_get(v___x_2357_, 0);
lean_inc(v_a_2358_);
lean_dec_ref_known(v___x_2357_, 1);
v___y_2345_ = v_ref_2356_;
v_a_2346_ = v_a_2358_;
goto v___jp_2344_;
}
else
{
lean_object* v___x_2359_; 
lean_dec_ref_known(v___x_2357_, 1);
v___x_2359_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2___closed__1);
v___y_2345_ = v_ref_2356_;
v_a_2346_ = v___x_2359_;
goto v___jp_2344_;
}
}
v___jp_2360_:
{
if (v_clsEnabled_2320_ == 0)
{
if (v___y_2361_ == 0)
{
lean_object* v___x_2362_; lean_object* v_traceState_2363_; lean_object* v_env_2364_; lean_object* v_nextMacroScope_2365_; lean_object* v_ngen_2366_; lean_object* v_auxDeclNGen_2367_; lean_object* v_cache_2368_; lean_object* v_recordedDeps_2369_; lean_object* v_messages_2370_; lean_object* v_infoState_2371_; lean_object* v_snapshotTasks_2372_; lean_object* v___x_2374_; uint8_t v_isShared_2375_; uint8_t v_isSharedCheck_2392_; 
lean_dec(v_snd_2341_);
lean_dec(v_fst_2340_);
lean_dec_ref(v_msg_2322_);
lean_dec_ref(v_tag_2318_);
lean_dec(v_cls_2316_);
v___x_2362_ = lean_st_ref_take(v___y_2327_);
v_traceState_2363_ = lean_ctor_get(v___x_2362_, 4);
v_env_2364_ = lean_ctor_get(v___x_2362_, 0);
v_nextMacroScope_2365_ = lean_ctor_get(v___x_2362_, 1);
v_ngen_2366_ = lean_ctor_get(v___x_2362_, 2);
v_auxDeclNGen_2367_ = lean_ctor_get(v___x_2362_, 3);
v_cache_2368_ = lean_ctor_get(v___x_2362_, 5);
v_recordedDeps_2369_ = lean_ctor_get(v___x_2362_, 6);
v_messages_2370_ = lean_ctor_get(v___x_2362_, 7);
v_infoState_2371_ = lean_ctor_get(v___x_2362_, 8);
v_snapshotTasks_2372_ = lean_ctor_get(v___x_2362_, 9);
v_isSharedCheck_2392_ = !lean_is_exclusive(v___x_2362_);
if (v_isSharedCheck_2392_ == 0)
{
v___x_2374_ = v___x_2362_;
v_isShared_2375_ = v_isSharedCheck_2392_;
goto v_resetjp_2373_;
}
else
{
lean_inc(v_snapshotTasks_2372_);
lean_inc(v_infoState_2371_);
lean_inc(v_messages_2370_);
lean_inc(v_recordedDeps_2369_);
lean_inc(v_cache_2368_);
lean_inc(v_traceState_2363_);
lean_inc(v_auxDeclNGen_2367_);
lean_inc(v_ngen_2366_);
lean_inc(v_nextMacroScope_2365_);
lean_inc(v_env_2364_);
lean_dec(v___x_2362_);
v___x_2374_ = lean_box(0);
v_isShared_2375_ = v_isSharedCheck_2392_;
goto v_resetjp_2373_;
}
v_resetjp_2373_:
{
uint64_t v_tid_2376_; lean_object* v_traces_2377_; lean_object* v___x_2379_; uint8_t v_isShared_2380_; uint8_t v_isSharedCheck_2391_; 
v_tid_2376_ = lean_ctor_get_uint64(v_traceState_2363_, sizeof(void*)*1);
v_traces_2377_ = lean_ctor_get(v_traceState_2363_, 0);
v_isSharedCheck_2391_ = !lean_is_exclusive(v_traceState_2363_);
if (v_isSharedCheck_2391_ == 0)
{
v___x_2379_ = v_traceState_2363_;
v_isShared_2380_ = v_isSharedCheck_2391_;
goto v_resetjp_2378_;
}
else
{
lean_inc(v_traces_2377_);
lean_dec(v_traceState_2363_);
v___x_2379_ = lean_box(0);
v_isShared_2380_ = v_isSharedCheck_2391_;
goto v_resetjp_2378_;
}
v_resetjp_2378_:
{
lean_object* v___x_2381_; lean_object* v___x_2383_; 
v___x_2381_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_2321_, v_traces_2377_);
lean_dec_ref(v_traces_2377_);
if (v_isShared_2380_ == 0)
{
lean_ctor_set(v___x_2379_, 0, v___x_2381_);
v___x_2383_ = v___x_2379_;
goto v_reusejp_2382_;
}
else
{
lean_object* v_reuseFailAlloc_2390_; 
v_reuseFailAlloc_2390_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2390_, 0, v___x_2381_);
lean_ctor_set_uint64(v_reuseFailAlloc_2390_, sizeof(void*)*1, v_tid_2376_);
v___x_2383_ = v_reuseFailAlloc_2390_;
goto v_reusejp_2382_;
}
v_reusejp_2382_:
{
lean_object* v___x_2385_; 
if (v_isShared_2375_ == 0)
{
lean_ctor_set(v___x_2374_, 4, v___x_2383_);
v___x_2385_ = v___x_2374_;
goto v_reusejp_2384_;
}
else
{
lean_object* v_reuseFailAlloc_2389_; 
v_reuseFailAlloc_2389_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2389_, 0, v_env_2364_);
lean_ctor_set(v_reuseFailAlloc_2389_, 1, v_nextMacroScope_2365_);
lean_ctor_set(v_reuseFailAlloc_2389_, 2, v_ngen_2366_);
lean_ctor_set(v_reuseFailAlloc_2389_, 3, v_auxDeclNGen_2367_);
lean_ctor_set(v_reuseFailAlloc_2389_, 4, v___x_2383_);
lean_ctor_set(v_reuseFailAlloc_2389_, 5, v_cache_2368_);
lean_ctor_set(v_reuseFailAlloc_2389_, 6, v_recordedDeps_2369_);
lean_ctor_set(v_reuseFailAlloc_2389_, 7, v_messages_2370_);
lean_ctor_set(v_reuseFailAlloc_2389_, 8, v_infoState_2371_);
lean_ctor_set(v_reuseFailAlloc_2389_, 9, v_snapshotTasks_2372_);
v___x_2385_ = v_reuseFailAlloc_2389_;
goto v_reusejp_2384_;
}
v_reusejp_2384_:
{
lean_object* v___x_2386_; lean_object* v___y_2387_; uint8_t v___y_2388_; 
v___x_2386_ = lean_st_ref_put(v___y_2327_, v___x_2385_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__2_spec__3___redArg(v_fst_2329_);
v___y_2387_ = _res.v0;
v___y_2388_ = _res.v1;
}
lean_dec(v_fst_2329_);
struct lean_results_1 _res = {v___y_2387_, v___y_2388_};
return _res;
}
}
}
}
}
else
{
goto v___jp_2355_;
}
}
else
{
goto v___jp_2355_;
}
}
v___jp_2393_:
{
double v___x_2395_; double v___x_2396_; double v___x_2397_; uint8_t v___x_2398_; 
v___x_2395_ = lean_unbox_float(v_snd_2341_);
v___x_2396_ = lean_unbox_float(v_fst_2340_);
v___x_2397_ = lean_float_sub(v___x_2395_, v___x_2396_);
v___x_2398_ = lean_float_decLt(v___y_2394_, v___x_2397_);
v___y_2361_ = v___x_2398_;
goto v___jp_2360_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__4___boxed(lean_object* v_cls_2409_, lean_object* v_collapsed_2410_, lean_object* v_tag_2411_, lean_object* v_opts_2412_, lean_object* v_clsEnabled_2413_, lean_object* v_oldTraces_2414_, lean_object* v_msg_2415_, lean_object* v_resStartStop_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_, lean_object* v___y_2420_, lean_object* v___y_2421_){
_start:
{
uint8_t v_collapsed_boxed_2422_; uint8_t v_clsEnabled_boxed_2423_; lean_object* v_res_2424_; 
v_collapsed_boxed_2422_ = lean_unbox(v_collapsed_2410_);
v_clsEnabled_boxed_2423_ = lean_unbox(v_clsEnabled_2413_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__4(v_cls_2409_, v_collapsed_boxed_2422_, v_tag_2411_, v_opts_2412_, v_clsEnabled_boxed_2423_, v_oldTraces_2414_, v_msg_2415_, v_resStartStop_2416_, v___y_2417_, v___y_2418_, v___y_2419_, v___y_2420_);
v_res_2424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2424_, 0, _res.v0);
}
lean_dec(v___y_2420_);
lean_dec_ref(v___y_2419_);
lean_dec(v___y_2418_);
lean_dec_ref(v___y_2417_);
lean_dec_ref(v_opts_2412_);
return v_res_2424_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27(lean_object* v_goal_2428_, lean_object* v_tactic_2429_, lean_object* v_allowFailure_2430_, lean_object* v_leavePercentHeartbeats_2431_, uint8_t v_includeStar_2432_, uint8_t v_collectAll_2433_, lean_object* v_a_2434_, lean_object* v_a_2435_, lean_object* v_a_2436_, lean_object* v_a_2437_){
_start:
{
lean_object* v_toCold_2439_; lean_object* v_options_2440_; lean_object* v_inheritedTraceOptions_2441_; uint8_t v_hasTrace_2442_; lean_object* v___x_2443_; 
v_toCold_2439_ = lean_ctor_get(v_a_2436_, 0);
v_options_2440_ = lean_ctor_get(v_toCold_2439_, 2);
v_inheritedTraceOptions_2441_ = lean_ctor_get(v_toCold_2439_, 11);
v_hasTrace_2442_ = lean_ctor_get_uint8(v_options_2440_, sizeof(void*)*1);
v___x_2443_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__1_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_));
if (v_hasTrace_2442_ == 0)
{
lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___f_2448_; lean_object* v___x_2449_; lean_object* v___y_2450_; uint8_t v___y_2451_; 
v___x_2444_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2436_);
v___x_2445_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___closed__0));
v___x_2446_ = lean_box(v_collectAll_2433_);
v___x_2447_ = lean_box(v_includeStar_2432_);
v___f_2448_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__1___boxed), 12, 7);
lean_closure_set(v___f_2448_, 0, v_leavePercentHeartbeats_2431_);
lean_closure_set(v___f_2448_, 1, v___x_2445_);
lean_closure_set(v___f_2448_, 2, v_tactic_2429_);
lean_closure_set(v___f_2448_, 3, v_allowFailure_2430_);
lean_closure_set(v___f_2448_, 4, v_goal_2428_);
lean_closure_set(v___f_2448_, 5, v___x_2446_);
lean_closure_set(v___f_2448_, 6, v___x_2447_);
v___x_2449_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__3___redArg(v___x_2443_, v___x_2444_, v___f_2448_, v___x_2449_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_);
v___y_2450_ = _res.v0;
v___y_2451_ = _res.v1;
}
lean_dec_ref(v___x_2444_);
struct lean_results_1 _res = {v___y_2450_, v___y_2451_};
return _res;
}
else
{
lean_object* v___f_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; uint8_t v___x_2456_; lean_object* v___y_2458_; lean_object* v___y_2459_; lean_object* v_a_2460_; lean_object* v___y_2474_; lean_object* v___y_2475_; lean_object* v_a_2476_; 
lean_inc(v_goal_2428_);
v___f_2452_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__2___boxed), 7, 1);
lean_closure_set(v___f_2452_, 0, v_goal_2428_);
v___x_2453_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn___closed__2_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2_));
v___x_2454_ = ((lean_object*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___lam__0___closed__4));
v___x_2455_ = lean_obj_once(&l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___closed__2, &l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___closed__2_once, _init_l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma___closed__2);
v___x_2456_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2441_, v_options_2440_, v___x_2455_);
if (v___x_2456_ == 0)
{
lean_object* v___x_2515_; uint8_t v___x_2516_; 
v___x_2515_ = l_Lean_trace_profiler;
v___x_2516_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__1(v_options_2440_, v___x_2515_);
if (v___x_2516_ == 0)
{
lean_object* v___x_2517_; uint8_t v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___f_2522_; lean_object* v___x_2523_; lean_object* v___y_2524_; uint8_t v___y_2525_; 
lean_dec_ref(v___f_2452_);
v___x_2517_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2436_);
v___x_2518_ = 0;
v___x_2519_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2519_, 0, v___x_2518_);
lean_ctor_set_uint8(v___x_2519_, 1, v_hasTrace_2442_);
lean_ctor_set_uint8(v___x_2519_, 2, v_hasTrace_2442_);
lean_ctor_set_uint8(v___x_2519_, 3, v_hasTrace_2442_);
v___x_2520_ = lean_box(v_collectAll_2433_);
v___x_2521_ = lean_box(v_includeStar_2432_);
v___f_2522_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__1___boxed), 12, 7);
lean_closure_set(v___f_2522_, 0, v_leavePercentHeartbeats_2431_);
lean_closure_set(v___f_2522_, 1, v___x_2519_);
lean_closure_set(v___f_2522_, 2, v_tactic_2429_);
lean_closure_set(v___f_2522_, 3, v_allowFailure_2430_);
lean_closure_set(v___f_2522_, 4, v_goal_2428_);
lean_closure_set(v___f_2522_, 5, v___x_2520_);
lean_closure_set(v___f_2522_, 6, v___x_2521_);
v___x_2523_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__3___redArg(v___x_2443_, v___x_2517_, v___f_2522_, v___x_2523_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_);
v___y_2524_ = _res.v0;
v___y_2525_ = _res.v1;
}
lean_dec_ref(v___x_2517_);
struct lean_results_1 _res = {v___y_2524_, v___y_2525_};
return _res;
}
else
{
goto v___jp_2486_;
}
}
else
{
goto v___jp_2486_;
}
v___jp_2457_:
{
lean_object* v___x_2461_; double v___x_2462_; double v___x_2463_; double v___x_2464_; double v___x_2465_; double v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; 
v___x_2461_ = lean_io_mono_nanos_now();
v___x_2462_ = lean_float_of_nat(v___y_2459_);
lean_dec(v___y_2459_);
v___x_2463_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2464_ = lean_float_div(v___x_2462_, v___x_2463_);
v___x_2465_ = lean_float_of_nat(v___x_2461_);
lean_dec(v___x_2461_);
v___x_2466_ = lean_float_div(v___x_2465_, v___x_2463_);
v___x_2467_ = lean_box_float(v___x_2464_);
v___x_2468_ = lean_box_float(v___x_2466_);
v___x_2469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2469_, 0, v___x_2467_);
lean_ctor_set(v___x_2469_, 1, v___x_2468_);
v___x_2470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2470_, 0, v_a_2460_);
lean_ctor_set(v___x_2470_, 1, v___x_2469_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__4(v___x_2453_, v_hasTrace_2442_, v___x_2454_, v_options_2440_, v___x_2456_, v___y_2458_, v___f_2452_, v___x_2470_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_);
}
v___jp_2473_:
{
lean_object* v___x_2477_; double v___x_2478_; double v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; 
v___x_2477_ = lean_io_get_num_heartbeats();
v___x_2478_ = lean_float_of_nat(v___y_2475_);
lean_dec(v___y_2475_);
v___x_2479_ = lean_float_of_nat(v___x_2477_);
lean_dec(v___x_2477_);
v___x_2480_ = lean_box_float(v___x_2478_);
v___x_2481_ = lean_box_float(v___x_2479_);
v___x_2482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2482_, 0, v___x_2480_);
lean_ctor_set(v___x_2482_, 1, v___x_2481_);
v___x_2483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2483_, 0, v_a_2476_);
lean_ctor_set(v___x_2483_, 1, v___x_2482_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__4(v___x_2453_, v_hasTrace_2442_, v___x_2454_, v_options_2440_, v___x_2456_, v___y_2474_, v___f_2452_, v___x_2483_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_);
}
v___jp_2486_:
{
lean_object* v___y_2487_; uint8_t v___y_2488_; lean_object* v___x_2489_; uint8_t v___x_2490_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__0___redArg(v_a_2437_);
v___y_2487_ = _res.v0;
v___y_2488_ = _res.v1;
}
v___x_2489_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2490_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearchLemma_spec__1(v_options_2440_, v___x_2489_);
if (v___x_2490_ == 0)
{
lean_object* v___x_2491_; lean_object* v___x_2492_; uint8_t v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___f_2497_; lean_object* v___x_2498_; lean_object* v___y_2499_; uint8_t v___y_2500_; 
v___x_2491_ = lean_io_mono_nanos_now();
v___x_2492_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2436_);
v___x_2493_ = 0;
v___x_2494_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2494_, 0, v___x_2493_);
lean_ctor_set_uint8(v___x_2494_, 1, v_hasTrace_2442_);
lean_ctor_set_uint8(v___x_2494_, 2, v_hasTrace_2442_);
lean_ctor_set_uint8(v___x_2494_, 3, v_hasTrace_2442_);
v___x_2495_ = lean_box(v_collectAll_2433_);
v___x_2496_ = lean_box(v_includeStar_2432_);
v___f_2497_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__1___boxed), 12, 7);
lean_closure_set(v___f_2497_, 0, v_leavePercentHeartbeats_2431_);
lean_closure_set(v___f_2497_, 1, v___x_2494_);
lean_closure_set(v___f_2497_, 2, v_tactic_2429_);
lean_closure_set(v___f_2497_, 3, v_allowFailure_2430_);
lean_closure_set(v___f_2497_, 4, v_goal_2428_);
lean_closure_set(v___f_2497_, 5, v___x_2495_);
lean_closure_set(v___f_2497_, 6, v___x_2496_);
v___x_2498_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__3___redArg(v___x_2443_, v___x_2492_, v___f_2497_, v___x_2498_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_);
v___y_2499_ = _res.v0;
v___y_2500_ = _res.v1;
}
lean_dec_ref(v___x_2492_);
if (v___y_2500_ == 0)
{
lean_object* v___x_2501_; 
v___x_2501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2501_, 0, v___y_2499_);
v___y_2458_ = v___y_2487_;
v___y_2459_ = v___x_2491_;
v_a_2460_ = v___x_2501_;
goto v___jp_2457_;
}
else
{
lean_object* v___x_2502_; 
v___x_2502_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2502_, 0, v___y_2499_);
v___y_2458_ = v___y_2487_;
v___y_2459_ = v___x_2491_;
v_a_2460_ = v___x_2502_;
goto v___jp_2457_;
}
}
else
{
lean_object* v___x_2503_; lean_object* v___x_2504_; uint8_t v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___f_2509_; lean_object* v___x_2510_; lean_object* v___y_2511_; uint8_t v___y_2512_; 
v___x_2503_ = lean_io_get_num_heartbeats();
v___x_2504_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2436_);
v___x_2505_ = 0;
v___x_2506_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2506_, 0, v___x_2505_);
lean_ctor_set_uint8(v___x_2506_, 1, v___x_2490_);
lean_ctor_set_uint8(v___x_2506_, 2, v___x_2490_);
lean_ctor_set_uint8(v___x_2506_, 3, v___x_2490_);
v___x_2507_ = lean_box(v_collectAll_2433_);
v___x_2508_ = lean_box(v_includeStar_2432_);
v___f_2509_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___lam__1___boxed), 12, 7);
lean_closure_set(v___f_2509_, 0, v_leavePercentHeartbeats_2431_);
lean_closure_set(v___f_2509_, 1, v___x_2506_);
lean_closure_set(v___f_2509_, 2, v_tactic_2429_);
lean_closure_set(v___f_2509_, 3, v_allowFailure_2430_);
lean_closure_set(v___f_2509_, 4, v_goal_2428_);
lean_closure_set(v___f_2509_, 5, v___x_2507_);
lean_closure_set(v___f_2509_, 6, v___x_2508_);
v___x_2510_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27_spec__3___redArg(v___x_2443_, v___x_2504_, v___f_2509_, v___x_2510_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_);
v___y_2511_ = _res.v0;
v___y_2512_ = _res.v1;
}
lean_dec_ref(v___x_2504_);
if (v___y_2512_ == 0)
{
lean_object* v___x_2513_; 
v___x_2513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2513_, 0, v___y_2511_);
v___y_2474_ = v___y_2487_;
v___y_2475_ = v___x_2503_;
v_a_2476_ = v___x_2513_;
goto v___jp_2473_;
}
else
{
lean_object* v___x_2514_; 
v___x_2514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2514_, 0, v___y_2511_);
v___y_2474_ = v___y_2487_;
v___y_2475_ = v___x_2503_;
v_a_2476_ = v___x_2514_;
goto v___jp_2473_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27___boxed(lean_object* v_goal_2526_, lean_object* v_tactic_2527_, lean_object* v_allowFailure_2528_, lean_object* v_leavePercentHeartbeats_2529_, lean_object* v_includeStar_2530_, lean_object* v_collectAll_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_){
_start:
{
uint8_t v_includeStar_boxed_2537_; uint8_t v_collectAll_boxed_2538_; lean_object* v_res_2539_; 
v_includeStar_boxed_2537_ = lean_unbox(v_includeStar_2530_);
v_collectAll_boxed_2538_ = lean_unbox(v_collectAll_2531_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27(v_goal_2526_, v_tactic_2527_, v_allowFailure_2528_, v_leavePercentHeartbeats_2529_, v_includeStar_boxed_2537_, v_collectAll_boxed_2538_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_);
v_res_2539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2539_, 0, _res.v0);
}
lean_dec(v_a_2535_);
lean_dec_ref(v_a_2534_);
lean_dec(v_a_2533_);
lean_dec_ref(v_a_2532_);
return v_res_2539_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LibrarySearch_librarySearch(lean_object* v_goal_2540_, lean_object* v_tactic_2541_, lean_object* v_allowFailure_2542_, lean_object* v_leavePercentHeartbeats_2543_, uint8_t v_includeStar_2544_, uint8_t v_collectAll_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_){
_start:
{
return l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_librarySearch_x27(v_goal_2540_, v_tactic_2541_, v_allowFailure_2542_, v_leavePercentHeartbeats_2543_, v_includeStar_2544_, v_collectAll_2545_, v_a_2546_, v_a_2547_, v_a_2548_, v_a_2549_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LibrarySearch_librarySearch___boxed(lean_object* v_goal_2553_, lean_object* v_tactic_2554_, lean_object* v_allowFailure_2555_, lean_object* v_leavePercentHeartbeats_2556_, lean_object* v_includeStar_2557_, lean_object* v_collectAll_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_){
_start:
{
uint8_t v_includeStar_boxed_2564_; uint8_t v_collectAll_boxed_2565_; lean_object* v_res_2566_; 
v_includeStar_boxed_2564_ = lean_unbox(v_includeStar_2557_);
v_collectAll_boxed_2565_ = lean_unbox(v_collectAll_2558_);
{
struct lean_results_1 _res = l_Lean_Meta_LibrarySearch_librarySearch(v_goal_2553_, v_tactic_2554_, v_allowFailure_2555_, v_leavePercentHeartbeats_2556_, v_includeStar_boxed_2564_, v_collectAll_boxed_2565_, v_a_2559_, v_a_2560_, v_a_2561_, v_a_2562_);
v_res_2566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2566_, 0, _res.v0);
}
lean_dec(v_a_2562_);
lean_dec_ref(v_a_2561_);
lean_dec(v_a_2560_);
lean_dec_ref(v_a_2559_);
return v_res_2566_;
}
}
lean_object* runtime_initialize_Lean_Meta_LazyDiscrTree(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_SolveByElim(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_Heartbeats(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Util(uint8_t builtin);
lean_object* runtime_initialize_Init_Try(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_LibrarySearch(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_LazyDiscrTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_SolveByElim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_Heartbeats(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Try(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_4259869437____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_472600257____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_LibrarySearch_instInhabitedDeclMod_default = _init_l_Lean_Meta_LibrarySearch_instInhabitedDeclMod_default();
l_Lean_Meta_LibrarySearch_instInhabitedDeclMod = _init_l_Lean_Meta_LibrarySearch_instInhabitedDeclMod();
res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_858108106____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_ext = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_ext);
lean_dec_ref(res);
l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_constantsPerImportTask = _init_l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_constantsPerImportTask();
lean_mark_persistent(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_constantsPerImportTask);
res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_2955776588____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_starLemmasExt = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_starLemmasExt);
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_initFn_00___x40_Lean_Meta_Tactic_LibrarySearch_989218885____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_abortSpeculationId = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_abortSpeculationId);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_LibrarySearch(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_LazyDiscrTree(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_SolveByElim(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Main(uint8_t builtin);
lean_object* initialize_Lean_Util_Heartbeats(uint8_t builtin);
lean_object* initialize_Init_Grind_Util(uint8_t builtin);
lean_object* initialize_Init_Try(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_LibrarySearch(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_LazyDiscrTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_SolveByElim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_Heartbeats(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Try(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_LibrarySearch(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_LibrarySearch(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_LibrarySearch(builtin);
}
#ifdef __cplusplus
}
#endif
