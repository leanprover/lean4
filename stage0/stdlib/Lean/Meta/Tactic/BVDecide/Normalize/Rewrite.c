// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.Normalize.Rewrite
// Imports: public import Lean.Meta.Tactic.BVDecide.Normalize.Basic import Lean.Meta.Tactic.BVDecide.Normalize.Simproc import Lean.Meta.Sym.Simp.Rewrite import Lean.Meta.Sym.Simp.EvalGround import Lean.Meta.Sym.DSimp import Lean.Meta.Sym.Simp.Forall import Lean.Meta.Sym.Simp.ControlFlow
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
struct lean_results_1 l_Lean_Meta_Sym_DSimp_zeta___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_DSimp_beta___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteDsimproc___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteSimproc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_Theorems_rewrite(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_Result_withContextDependent(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_DSimp_evalGround___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFalse(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_simpControl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Tactic_BVDecide_bvNormalizeExt;
struct lean_results_1 l_Lean_Meta_Sym_Simp_SymSimpExtension_getTheorems___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_evalGround___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_mkDischargerFromSimproc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Sym_Simp_EvalGround_0__Lean_Meta_Sym_Simp_evalGroundCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_usize_to_nat(size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__4___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "rewriteRules simproc statistics:"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__1_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "BVDecide"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__2_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__3_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ofProp"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__1_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__2_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__5_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__3_value),LEAN_SCALAR_PTR_LITERAL(189, 0, 62, 153, 37, 253, 54, 88)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__5_value_aux_3),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__4_value),LEAN_SCALAR_PTR_LITERAL(153, 71, 30, 209, 57, 12, 129, 48)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__8___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6_spec__7(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__9___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___boxed(lean_object**);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "bv"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(139, 41, 106, 94, 234, 34, 111, 146)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__6_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__8(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__1_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__2___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__2_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__3___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__3_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__4___boxed, .m_arity = 13, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__3_value)} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__4_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___boxed, .m_arity = 13, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__4_value)} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__5_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___boxed, .m_arity = 12, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(255) << 1) | 1)),((lean_object*)(((size_t)(65536) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__7_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_evalGround___boxed, .m_arity = 12, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__7_value)} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__8_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_mkDischargerFromSimproc___boxed, .m_arity = 12, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__8_value)} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__9 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__9_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__10;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__11;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__12;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(255) << 1) | 1)),((lean_object*)(((size_t)(65536) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__13 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__13_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__9___boxed, .m_arity = 13, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__13_value),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__5_value)} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__14 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__14_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__14_value),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__2_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__15 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__15_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__16 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__16_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "  ==>  "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___lam__0___boxed, .m_arity = 16, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "rewriteRules"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__1_value),LEAN_SCALAR_PTR_LITERAL(39, 217, 1, 104, 84, 94, 139, 227)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__2_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___boxed, .m_arity = 14, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__0_value)} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__2_value),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__3_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__4_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg___lam__0(lean_object* v_x_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_){
_start:
{
lean_object* v___x_14_; 
lean_inc(v___y_8_);
lean_inc_ref(v___y_7_);
lean_inc(v___y_6_);
lean_inc_ref(v___y_5_);
lean_inc(v___y_4_);
lean_inc(v___y_3_);
lean_inc_ref(v___y_2_);
v___x_14_ = lean_apply_12(v_x_1_, v___y_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_, v___y_11_, v___y_12_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_14_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_14_);
lean_dec_ref(v___x_14_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg___lam__0___boxed(lean_object* v_x_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_){
_start:
{
lean_object* v_res_28_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg___lam__0(v_x_15_, v___y_16_, v___y_17_, v___y_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_);
v_res_28_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_28_, 0, _res.v0);
}
lean_dec(v___y_22_);
lean_dec_ref(v___y_21_);
lean_dec(v___y_20_);
lean_dec_ref(v___y_19_);
lean_dec(v___y_18_);
lean_dec(v___y_17_);
lean_dec_ref(v___y_16_);
return v_res_28_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg(lean_object* v_mvarId_29_, lean_object* v_x_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
lean_object* v___f_43_; lean_object* v___y_44_; uint8_t v___y_45_; 
lean_inc(v___y_37_);
lean_inc_ref(v___y_36_);
lean_inc(v___y_35_);
lean_inc_ref(v___y_34_);
lean_inc(v___y_33_);
lean_inc(v___y_32_);
lean_inc_ref(v___y_31_);
v___f_43_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg___lam__0___boxed), 13, 8);
lean_closure_set(v___f_43_, 0, v_x_30_);
lean_closure_set(v___f_43_, 1, v___y_31_);
lean_closure_set(v___f_43_, 2, v___y_32_);
lean_closure_set(v___f_43_, 3, v___y_33_);
lean_closure_set(v___f_43_, 4, v___y_34_);
lean_closure_set(v___f_43_, 5, v___y_35_);
lean_closure_set(v___f_43_, 6, v___y_36_);
lean_closure_set(v___f_43_, 7, v___y_37_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_29_, v___f_43_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
v___y_44_ = _res.v0;
v___y_45_ = _res.v1;
}
if (v___y_45_ == 0)
{
struct lean_results_1 _res = {v___y_44_, v___y_45_};
return _res;
}
else
{
uint8_t v_tag_46_; 
v_tag_46_ = 1;
struct lean_results_1 _res = {v___y_44_, v_tag_46_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg___boxed(lean_object* v_mvarId_47_, lean_object* v_x_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_){
_start:
{
lean_object* v_res_61_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg(v_mvarId_47_, v_x_48_, v___y_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v_res_61_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_61_, 0, _res.v0);
}
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
lean_dec(v___y_57_);
lean_dec_ref(v___y_56_);
lean_dec(v___y_55_);
lean_dec_ref(v___y_54_);
lean_dec(v___y_53_);
lean_dec_ref(v___y_52_);
lean_dec(v___y_51_);
lean_dec(v___y_50_);
lean_dec_ref(v___y_49_);
return v_res_61_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0(lean_object* v_00_u03b1_62_, lean_object* v_mvarId_63_, lean_object* v_x_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg(v_mvarId_63_, v_x_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_, v___y_71_, v___y_72_, v___y_73_, v___y_74_, v___y_75_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___boxed(lean_object* v_00_u03b1_79_, lean_object* v_mvarId_80_, lean_object* v_x_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_){
_start:
{
lean_object* v_res_94_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0(v_00_u03b1_79_, v_mvarId_80_, v_x_81_, v___y_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_);
v_res_94_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_94_, 0, _res.v0);
}
lean_dec(v___y_92_);
lean_dec_ref(v___y_91_);
lean_dec(v___y_90_);
lean_dec_ref(v___y_89_);
lean_dec(v___y_88_);
lean_dec_ref(v___y_87_);
lean_dec(v___y_86_);
lean_dec_ref(v___y_85_);
lean_dec(v___y_84_);
lean_dec(v___y_83_);
lean_dec_ref(v___y_82_);
return v_res_94_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_95_ = lean_unsigned_to_nat(32u);
v___x_96_ = lean_mk_empty_array_with_capacity(v___x_95_);
v___x_97_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_97_, 0, v___x_96_);
return v___x_97_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__1(void){
_start:
{
size_t v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; 
v___x_98_ = ((size_t)5ULL);
v___x_99_ = lean_unsigned_to_nat(0u);
v___x_100_ = lean_unsigned_to_nat(32u);
v___x_101_ = lean_mk_empty_array_with_capacity(v___x_100_);
v___x_102_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__0);
v___x_103_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_103_, 0, v___x_102_);
lean_ctor_set(v___x_103_, 1, v___x_101_);
lean_ctor_set(v___x_103_, 2, v___x_99_);
lean_ctor_set(v___x_103_, 3, v___x_99_);
lean_ctor_set_usize(v___x_103_, 4, v___x_98_);
return v___x_103_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg(lean_object* v___y_104_){
_start:
{
lean_object* v___x_106_; lean_object* v_traceState_107_; lean_object* v_traces_108_; lean_object* v___x_109_; lean_object* v_traceState_110_; lean_object* v_env_111_; lean_object* v_nextMacroScope_112_; lean_object* v_ngen_113_; lean_object* v_auxDeclNGen_114_; lean_object* v_cache_115_; lean_object* v_recordedDeps_116_; lean_object* v_messages_117_; lean_object* v_infoState_118_; lean_object* v_snapshotTasks_119_; lean_object* v___x_121_; uint8_t v_isShared_122_; uint8_t v_isSharedCheck_138_; 
v___x_106_ = lean_st_ref_get(v___y_104_);
v_traceState_107_ = lean_ctor_get(v___x_106_, 4);
lean_inc_ref(v_traceState_107_);
lean_dec(v___x_106_);
v_traces_108_ = lean_ctor_get(v_traceState_107_, 0);
lean_inc_ref(v_traces_108_);
lean_dec_ref(v_traceState_107_);
v___x_109_ = lean_st_ref_take(v___y_104_);
v_traceState_110_ = lean_ctor_get(v___x_109_, 4);
v_env_111_ = lean_ctor_get(v___x_109_, 0);
v_nextMacroScope_112_ = lean_ctor_get(v___x_109_, 1);
v_ngen_113_ = lean_ctor_get(v___x_109_, 2);
v_auxDeclNGen_114_ = lean_ctor_get(v___x_109_, 3);
v_cache_115_ = lean_ctor_get(v___x_109_, 5);
v_recordedDeps_116_ = lean_ctor_get(v___x_109_, 6);
v_messages_117_ = lean_ctor_get(v___x_109_, 7);
v_infoState_118_ = lean_ctor_get(v___x_109_, 8);
v_snapshotTasks_119_ = lean_ctor_get(v___x_109_, 9);
v_isSharedCheck_138_ = !lean_is_exclusive(v___x_109_);
if (v_isSharedCheck_138_ == 0)
{
v___x_121_ = v___x_109_;
v_isShared_122_ = v_isSharedCheck_138_;
goto v_resetjp_120_;
}
else
{
lean_inc(v_snapshotTasks_119_);
lean_inc(v_infoState_118_);
lean_inc(v_messages_117_);
lean_inc(v_recordedDeps_116_);
lean_inc(v_cache_115_);
lean_inc(v_traceState_110_);
lean_inc(v_auxDeclNGen_114_);
lean_inc(v_ngen_113_);
lean_inc(v_nextMacroScope_112_);
lean_inc(v_env_111_);
lean_dec(v___x_109_);
v___x_121_ = lean_box(0);
v_isShared_122_ = v_isSharedCheck_138_;
goto v_resetjp_120_;
}
v_resetjp_120_:
{
uint64_t v_tid_123_; lean_object* v___x_125_; uint8_t v_isShared_126_; uint8_t v_isSharedCheck_136_; 
v_tid_123_ = lean_ctor_get_uint64(v_traceState_110_, sizeof(void*)*1);
v_isSharedCheck_136_ = !lean_is_exclusive(v_traceState_110_);
if (v_isSharedCheck_136_ == 0)
{
lean_object* v_unused_137_; 
v_unused_137_ = lean_ctor_get(v_traceState_110_, 0);
lean_dec(v_unused_137_);
v___x_125_ = v_traceState_110_;
v_isShared_126_ = v_isSharedCheck_136_;
goto v_resetjp_124_;
}
else
{
lean_dec(v_traceState_110_);
v___x_125_ = lean_box(0);
v_isShared_126_ = v_isSharedCheck_136_;
goto v_resetjp_124_;
}
v_resetjp_124_:
{
lean_object* v___x_127_; lean_object* v___x_129_; 
v___x_127_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__1);
if (v_isShared_126_ == 0)
{
lean_ctor_set(v___x_125_, 0, v___x_127_);
v___x_129_ = v___x_125_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_135_; 
v_reuseFailAlloc_135_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_135_, 0, v___x_127_);
lean_ctor_set_uint64(v_reuseFailAlloc_135_, sizeof(void*)*1, v_tid_123_);
v___x_129_ = v_reuseFailAlloc_135_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
lean_object* v___x_131_; 
if (v_isShared_122_ == 0)
{
lean_ctor_set(v___x_121_, 4, v___x_129_);
v___x_131_ = v___x_121_;
goto v_reusejp_130_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v_env_111_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v_nextMacroScope_112_);
lean_ctor_set(v_reuseFailAlloc_134_, 2, v_ngen_113_);
lean_ctor_set(v_reuseFailAlloc_134_, 3, v_auxDeclNGen_114_);
lean_ctor_set(v_reuseFailAlloc_134_, 4, v___x_129_);
lean_ctor_set(v_reuseFailAlloc_134_, 5, v_cache_115_);
lean_ctor_set(v_reuseFailAlloc_134_, 6, v_recordedDeps_116_);
lean_ctor_set(v_reuseFailAlloc_134_, 7, v_messages_117_);
lean_ctor_set(v_reuseFailAlloc_134_, 8, v_infoState_118_);
lean_ctor_set(v_reuseFailAlloc_134_, 9, v_snapshotTasks_119_);
v___x_131_ = v_reuseFailAlloc_134_;
goto v_reusejp_130_;
}
v_reusejp_130_:
{
lean_object* v___x_132_; uint8_t v_tag_133_; 
v___x_132_ = lean_st_ref_put(v___y_104_, v___x_131_);
v_tag_133_ = 0;
struct lean_results_1 _res = {v_traces_108_, v_tag_133_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___boxed(lean_object* v___y_139_, lean_object* v___y_140_){
_start:
{
lean_object* v_res_141_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg(v___y_139_);
v_res_141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_141_, 0, _res.v0);
}
lean_dec(v___y_139_);
return v_res_141_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3(lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg(v___y_152_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___boxed(lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_){
_start:
{
lean_object* v_res_168_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3(v___y_156_, v___y_157_, v___y_158_, v___y_159_, v___y_160_, v___y_161_, v___y_162_, v___y_163_, v___y_164_, v___y_165_, v___y_166_);
v_res_168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_168_, 0, _res.v0);
}
lean_dec(v___y_166_);
lean_dec_ref(v___y_165_);
lean_dec(v___y_164_);
lean_dec_ref(v___y_163_);
lean_dec(v___y_162_);
lean_dec_ref(v___y_161_);
lean_dec(v___y_160_);
lean_dec_ref(v___y_159_);
lean_dec(v___y_158_);
lean_dec(v___y_157_);
lean_dec_ref(v___y_156_);
return v_res_168_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__4(lean_object* v_opts_169_, lean_object* v_opt_170_){
_start:
{
lean_object* v_name_171_; lean_object* v_defValue_172_; lean_object* v_map_173_; lean_object* v___x_174_; 
v_name_171_ = lean_ctor_get(v_opt_170_, 0);
v_defValue_172_ = lean_ctor_get(v_opt_170_, 1);
v_map_173_ = lean_ctor_get(v_opts_169_, 0);
v___x_174_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_173_, v_name_171_);
if (!lean_is_scalar(v___x_174_))
{
lean_object* v_val_176_; 
v_val_176_ = lean_ctor_get(v___x_174_, 0);
lean_inc(v_val_176_);
lean_dec_ref_known(v___x_174_, 1);
if (lean_obj_tag(v_val_176_) == 1)
{
uint8_t v_v_177_; 
v_v_177_ = lean_ctor_get_uint8(v_val_176_, 0);
lean_dec_ref_known(v_val_176_, 0);
return v_v_177_;
}
else
{
uint8_t v___x_178_; 
lean_dec(v_val_176_);
v___x_178_ = lean_unbox(v_defValue_172_);
return v___x_178_;
}
}
else
{
uint8_t v___x_175_; 
v___x_175_ = lean_unbox(v_defValue_172_);
return v___x_175_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__4___boxed(lean_object* v_opts_179_, lean_object* v_opt_180_){
_start:
{
uint8_t v_res_181_; lean_object* v_r_182_; 
v_res_181_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__4(v_opts_179_, v_opt_180_);
lean_dec_ref(v_opt_180_);
lean_dec_ref(v_opts_179_);
v_r_182_ = lean_box(v_res_181_);
return v_r_182_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0(lean_object* v_x_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_){
_start:
{
lean_object* v___x_201_; uint8_t v_tag_202_; 
v___x_201_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__2));
v_tag_202_ = 0;
struct lean_results_1 _res = {v___x_201_, v_tag_202_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___boxed(lean_object* v_x_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_){
_start:
{
lean_object* v_res_216_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0(v_x_203_, v___y_204_, v___y_205_, v___y_206_, v___y_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_, v___y_212_, v___y_213_, v___y_214_);
v_res_216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_216_, 0, _res.v0);
}
lean_dec(v___y_214_);
lean_dec_ref(v___y_213_);
lean_dec(v___y_212_);
lean_dec_ref(v___y_211_);
lean_dec(v___y_210_);
lean_dec_ref(v___y_209_);
lean_dec(v___y_208_);
lean_dec_ref(v___y_207_);
lean_dec(v___y_206_);
lean_dec(v___y_205_);
lean_dec_ref(v___y_204_);
lean_dec_ref(v_x_203_);
return v_res_216_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1(lean_object* v_a_217_, lean_object* v_b_218_){
_start:
{
lean_object* v_snd_219_; lean_object* v_snd_220_; uint8_t v___x_221_; 
v_snd_219_ = lean_ctor_get(v_b_218_, 1);
v_snd_220_ = lean_ctor_get(v_a_217_, 1);
v___x_221_ = lean_nat_dec_lt(v_snd_219_, v_snd_220_);
return v___x_221_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1___boxed(lean_object* v_a_222_, lean_object* v_b_223_){
_start:
{
uint8_t v_res_224_; lean_object* v_r_225_; 
v_res_224_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1(v_a_222_, v_b_223_);
lean_dec_ref(v_b_223_);
lean_dec_ref(v_a_222_);
v_r_225_ = lean_box(v_res_224_);
return v_r_225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__2(lean_object* v_x_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_){
_start:
{
lean_object* v___x_239_; uint8_t v_tag_240_; 
v___x_239_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__2___closed__0));
v_tag_240_ = 0;
struct lean_results_1 _res = {v___x_239_, v_tag_240_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__2___boxed(lean_object* v_x_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_){
_start:
{
lean_object* v_res_252_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__2(v_x_241_, v___y_242_, v___y_243_, v___y_244_, v___y_245_, v___y_246_, v___y_247_, v___y_248_, v___y_249_, v___y_250_);
v_res_252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_252_, 0, _res.v0);
}
lean_dec(v___y_250_);
lean_dec_ref(v___y_249_);
lean_dec(v___y_248_);
lean_dec_ref(v___y_247_);
lean_dec(v___y_246_);
lean_dec_ref(v___y_245_);
lean_dec(v___y_244_);
lean_dec_ref(v___y_243_);
lean_dec(v___y_242_);
lean_dec_ref(v_x_241_);
return v_res_252_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__3(lean_object* v_x_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_){
_start:
{
lean_object* v___y_265_; uint8_t v___y_266_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_beta___redArg(v___y_254_, v___y_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_);
v___y_265_ = _res.v0;
v___y_266_ = _res.v1;
}
if (v___y_266_ == 0)
{
if (lean_obj_tag(v___y_265_) == 0)
{
uint8_t v_done_267_; 
v_done_267_ = lean_ctor_get_uint8(v___y_265_, 0);
if (v_done_267_ == 0)
{
lean_dec_ref_known(v___y_265_, 0);
return l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteDsimproc___redArg(v___y_254_, v___y_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_);
}
else
{
lean_dec_ref(v___y_254_);
struct lean_results_1 _res = {v___y_265_, v___y_266_};
return _res;
}
}
else
{
uint8_t v_done_270_; 
lean_dec_ref(v___y_254_);
v_done_270_ = lean_ctor_get_uint8(v___y_265_, sizeof(void*)*1);
if (v_done_270_ == 0)
{
lean_object* v_e_x27_271_; lean_object* v___x_273_; uint8_t v_isShared_274_; uint8_t v_isSharedCheck_282_; 
v_e_x27_271_ = lean_ctor_get(v___y_265_, 0);
v_isSharedCheck_282_ = !lean_is_exclusive(v___y_265_);
if (v_isSharedCheck_282_ == 0)
{
v___x_273_ = v___y_265_;
v_isShared_274_ = v_isSharedCheck_282_;
goto v_resetjp_272_;
}
else
{
lean_inc(v_e_x27_271_);
lean_dec(v___y_265_);
v___x_273_ = lean_box(0);
v_isShared_274_ = v_isSharedCheck_282_;
goto v_resetjp_272_;
}
v_resetjp_272_:
{
lean_object* v___y_275_; uint8_t v___y_276_; 
lean_inc_ref(v_e_x27_271_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteDsimproc___redArg(v_e_x27_271_, v___y_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_);
v___y_275_ = _res.v0;
v___y_276_ = _res.v1;
}
if (v___y_276_ == 0)
{
if (lean_obj_tag(v___y_275_) == 0)
{
uint8_t v_done_277_; lean_object* v___x_279_; 
v_done_277_ = lean_ctor_get_uint8(v___y_275_, 0);
lean_dec_ref_known(v___y_275_, 0);
if (v_isShared_274_ == 0)
{
v___x_279_ = v___x_273_;
goto v_reusejp_278_;
}
else
{
lean_object* v_reuseFailAlloc_281_; 
v_reuseFailAlloc_281_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_281_, 0, v_e_x27_271_);
v___x_279_ = v_reuseFailAlloc_281_;
goto v_reusejp_278_;
}
v_reusejp_278_:
{
uint8_t v_tag_280_; 
lean_ctor_set_uint8(v___x_279_, sizeof(void*)*1, v_done_277_);
v_tag_280_ = 0;
struct lean_results_1 _res = {v___x_279_, v_tag_280_};
return _res;
}
}
else
{
lean_del_object(v___x_273_);
lean_dec_ref(v_e_x27_271_);
struct lean_results_1 _res = {v___y_275_, v___y_276_};
return _res;
}
}
else
{
lean_del_object(v___x_273_);
lean_dec_ref(v_e_x27_271_);
struct lean_results_1 _res = {v___y_275_, v___y_276_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_265_, v___y_266_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_254_);
struct lean_results_1 _res = {v___y_265_, v___y_266_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__3___boxed(lean_object* v_x_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_){
_start:
{
lean_object* v_res_295_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__3(v_x_283_, v___y_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_, v___y_291_, v___y_292_, v___y_293_);
v_res_295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_295_, 0, _res.v0);
}
lean_dec(v___y_293_);
lean_dec_ref(v___y_292_);
lean_dec(v___y_291_);
lean_dec_ref(v___y_290_);
lean_dec(v___y_289_);
lean_dec_ref(v___y_288_);
lean_dec(v___y_287_);
lean_dec_ref(v___y_286_);
lean_dec(v___y_285_);
return v_res_295_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__4(lean_object* v___f_296_, lean_object* v_x_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_){
_start:
{
lean_object* v___x_309_; lean_object* v___y_310_; uint8_t v___y_311_; 
v___x_309_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg(v___y_298_, v___y_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_);
v___y_310_ = _res.v0;
v___y_311_ = _res.v1;
}
if (v___y_311_ == 0)
{
if (lean_obj_tag(v___y_310_) == 0)
{
uint8_t v_done_312_; 
v_done_312_ = lean_ctor_get_uint8(v___y_310_, 0);
if (v_done_312_ == 0)
{
lean_object* v___x_313_; 
lean_dec_ref_known(v___y_310_, 0);
lean_inc(v___y_307_);
lean_inc_ref(v___y_306_);
lean_inc(v___y_305_);
lean_inc_ref(v___y_304_);
lean_inc(v___y_303_);
lean_inc_ref(v___y_302_);
lean_inc(v___y_301_);
lean_inc_ref(v___y_300_);
lean_inc(v___y_299_);
v___x_313_ = lean_apply_12(v___f_296_, v___x_309_, v___y_298_, v___y_299_, v___y_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_313_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_313_);
lean_dec_ref(v___x_313_);
return _res;
}
else
{
lean_dec_ref(v___y_298_);
lean_dec_ref(v___f_296_);
struct lean_results_1 _res = {v___y_310_, v___y_311_};
return _res;
}
}
else
{
uint8_t v_done_314_; 
lean_dec_ref(v___y_298_);
v_done_314_ = lean_ctor_get_uint8(v___y_310_, sizeof(void*)*1);
if (v_done_314_ == 0)
{
lean_object* v_e_x27_315_; lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_326_; 
v_e_x27_315_ = lean_ctor_get(v___y_310_, 0);
v_isSharedCheck_326_ = !lean_is_exclusive(v___y_310_);
if (v_isSharedCheck_326_ == 0)
{
v___x_317_ = v___y_310_;
v_isShared_318_ = v_isSharedCheck_326_;
goto v_resetjp_316_;
}
else
{
lean_inc(v_e_x27_315_);
lean_dec(v___y_310_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_326_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
lean_object* v___x_319_; 
lean_inc(v___y_307_);
lean_inc_ref(v___y_306_);
lean_inc(v___y_305_);
lean_inc_ref(v___y_304_);
lean_inc(v___y_303_);
lean_inc_ref(v___y_302_);
lean_inc(v___y_301_);
lean_inc_ref(v___y_300_);
lean_inc(v___y_299_);
lean_inc_ref(v_e_x27_315_);
v___x_319_ = lean_apply_12(v___f_296_, v___x_309_, v_e_x27_315_, v___y_299_, v___y_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_, lean_box(0));
if (lean_ptr_tag(v___x_319_) == 0)
{
lean_object* v_a_320_; 
v_a_320_ = lean_ctor_get(v___x_319_, 0);
lean_inc(v_a_320_);
if (lean_obj_tag(v_a_320_) == 0)
{
uint8_t v_done_321_; lean_object* v___x_323_; 
lean_dec_ref_known(v___x_319_, 1);
v_done_321_ = lean_ctor_get_uint8(v_a_320_, 0);
lean_dec_ref_known(v_a_320_, 0);
if (v_isShared_318_ == 0)
{
v___x_323_ = v___x_317_;
goto v_reusejp_322_;
}
else
{
lean_object* v_reuseFailAlloc_325_; 
v_reuseFailAlloc_325_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_325_, 0, v_e_x27_315_);
v___x_323_ = v_reuseFailAlloc_325_;
goto v_reusejp_322_;
}
v_reusejp_322_:
{
uint8_t v_tag_324_; 
lean_ctor_set_uint8(v___x_323_, sizeof(void*)*1, v_done_321_);
v_tag_324_ = 0;
struct lean_results_1 _res = {v___x_323_, v_tag_324_};
return _res;
}
}
else
{
lean_dec_ref_known(v_a_320_, 1);
lean_del_object(v___x_317_);
lean_dec_ref(v_e_x27_315_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_319_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_319_);
lean_dec_ref(v___x_319_);
return _res;
}
}
else
{
lean_del_object(v___x_317_);
lean_dec_ref(v_e_x27_315_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_319_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_319_);
lean_dec_ref(v___x_319_);
return _res;
}
}
}
else
{
lean_dec_ref(v___f_296_);
struct lean_results_1 _res = {v___y_310_, v___y_311_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_298_);
lean_dec_ref(v___f_296_);
struct lean_results_1 _res = {v___y_310_, v___y_311_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__4___boxed(lean_object* v___f_327_, lean_object* v_x_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
lean_object* v_res_340_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__4(v___f_327_, v_x_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_);
v_res_340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_340_, 0, _res.v0);
}
lean_dec(v___y_338_);
lean_dec_ref(v___y_337_);
lean_dec(v___y_336_);
lean_dec_ref(v___y_335_);
lean_dec(v___y_334_);
lean_dec_ref(v___y_333_);
lean_dec(v___y_332_);
lean_dec_ref(v___y_331_);
lean_dec(v___y_330_);
return v_res_340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5(lean_object* v___f_341_, lean_object* v_x_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_){
_start:
{
lean_object* v___x_354_; lean_object* v___y_355_; uint8_t v___y_356_; 
v___x_354_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_zeta___redArg(v___y_343_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_);
v___y_355_ = _res.v0;
v___y_356_ = _res.v1;
}
if (v___y_356_ == 0)
{
if (lean_obj_tag(v___y_355_) == 0)
{
uint8_t v_done_357_; 
v_done_357_ = lean_ctor_get_uint8(v___y_355_, 0);
if (v_done_357_ == 0)
{
lean_object* v___x_358_; 
lean_dec_ref_known(v___y_355_, 0);
lean_inc(v___y_352_);
lean_inc_ref(v___y_351_);
lean_inc(v___y_350_);
lean_inc_ref(v___y_349_);
lean_inc(v___y_348_);
lean_inc_ref(v___y_347_);
lean_inc(v___y_346_);
lean_inc_ref(v___y_345_);
lean_inc(v___y_344_);
v___x_358_ = lean_apply_12(v___f_341_, v___x_354_, v___y_343_, v___y_344_, v___y_345_, v___y_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_358_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_358_);
lean_dec_ref(v___x_358_);
return _res;
}
else
{
lean_dec_ref(v___y_343_);
lean_dec_ref(v___f_341_);
struct lean_results_1 _res = {v___y_355_, v___y_356_};
return _res;
}
}
else
{
uint8_t v_done_359_; 
lean_dec_ref(v___y_343_);
v_done_359_ = lean_ctor_get_uint8(v___y_355_, sizeof(void*)*1);
if (v_done_359_ == 0)
{
lean_object* v_e_x27_360_; lean_object* v___x_362_; uint8_t v_isShared_363_; uint8_t v_isSharedCheck_371_; 
v_e_x27_360_ = lean_ctor_get(v___y_355_, 0);
v_isSharedCheck_371_ = !lean_is_exclusive(v___y_355_);
if (v_isSharedCheck_371_ == 0)
{
v___x_362_ = v___y_355_;
v_isShared_363_ = v_isSharedCheck_371_;
goto v_resetjp_361_;
}
else
{
lean_inc(v_e_x27_360_);
lean_dec(v___y_355_);
v___x_362_ = lean_box(0);
v_isShared_363_ = v_isSharedCheck_371_;
goto v_resetjp_361_;
}
v_resetjp_361_:
{
lean_object* v___x_364_; 
lean_inc(v___y_352_);
lean_inc_ref(v___y_351_);
lean_inc(v___y_350_);
lean_inc_ref(v___y_349_);
lean_inc(v___y_348_);
lean_inc_ref(v___y_347_);
lean_inc(v___y_346_);
lean_inc_ref(v___y_345_);
lean_inc(v___y_344_);
lean_inc_ref(v_e_x27_360_);
v___x_364_ = lean_apply_12(v___f_341_, v___x_354_, v_e_x27_360_, v___y_344_, v___y_345_, v___y_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, lean_box(0));
if (lean_ptr_tag(v___x_364_) == 0)
{
lean_object* v_a_365_; 
v_a_365_ = lean_ctor_get(v___x_364_, 0);
lean_inc(v_a_365_);
if (lean_obj_tag(v_a_365_) == 0)
{
uint8_t v_done_366_; lean_object* v___x_368_; 
lean_dec_ref_known(v___x_364_, 1);
v_done_366_ = lean_ctor_get_uint8(v_a_365_, 0);
lean_dec_ref_known(v_a_365_, 0);
if (v_isShared_363_ == 0)
{
v___x_368_ = v___x_362_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_370_; 
v_reuseFailAlloc_370_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_370_, 0, v_e_x27_360_);
v___x_368_ = v_reuseFailAlloc_370_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
uint8_t v_tag_369_; 
lean_ctor_set_uint8(v___x_368_, sizeof(void*)*1, v_done_366_);
v_tag_369_ = 0;
struct lean_results_1 _res = {v___x_368_, v_tag_369_};
return _res;
}
}
else
{
lean_dec_ref_known(v_a_365_, 1);
lean_del_object(v___x_362_);
lean_dec_ref(v_e_x27_360_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_364_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_364_);
lean_dec_ref(v___x_364_);
return _res;
}
}
else
{
lean_del_object(v___x_362_);
lean_dec_ref(v_e_x27_360_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_364_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_364_);
lean_dec_ref(v___x_364_);
return _res;
}
}
}
else
{
lean_dec_ref(v___f_341_);
struct lean_results_1 _res = {v___y_355_, v___y_356_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_343_);
lean_dec_ref(v___f_341_);
struct lean_results_1 _res = {v___y_355_, v___y_356_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___boxed(lean_object* v___f_372_, lean_object* v_x_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_){
_start:
{
lean_object* v_res_385_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5(v___f_372_, v_x_373_, v___y_374_, v___y_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
v_res_385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_385_, 0, _res.v0);
}
lean_dec(v___y_383_);
lean_dec_ref(v___y_382_);
lean_dec(v___y_381_);
lean_dec_ref(v___y_380_);
lean_dec(v___y_379_);
lean_dec_ref(v___y_378_);
lean_dec(v___y_377_);
lean_dec_ref(v___y_376_);
lean_dec(v___y_375_);
return v_res_385_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6(uint8_t v___x_397_, lean_object* v_e_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
lean_object* v___x_409_; lean_object* v___x_410_; uint8_t v___x_411_; 
v___x_409_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___closed__5));
v___x_410_ = lean_unsigned_to_nat(1u);
v___x_411_ = l_Lean_Expr_isAppOfArity(v_e_398_, v___x_409_, v___x_410_);
if (v___x_411_ == 0)
{
lean_object* v___y_412_; uint8_t v___y_413_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_simpControl(v_e_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_);
v___y_412_ = _res.v0;
v___y_413_ = _res.v1;
}
if (v___y_413_ == 0)
{
if (lean_obj_tag(v___y_412_) == 0)
{
uint8_t v_contextDependent_414_; lean_object* v___x_416_; uint8_t v_isShared_417_; uint8_t v_isSharedCheck_422_; 
v_contextDependent_414_ = lean_ctor_get_uint8(v___y_412_, 1);
v_isSharedCheck_422_ = !lean_is_exclusive(v___y_412_);
if (v_isSharedCheck_422_ == 0)
{
v___x_416_ = v___y_412_;
v_isShared_417_ = v_isSharedCheck_422_;
goto v_resetjp_415_;
}
else
{
lean_dec(v___y_412_);
v___x_416_ = lean_box(0);
v_isShared_417_ = v_isSharedCheck_422_;
goto v_resetjp_415_;
}
v_resetjp_415_:
{
lean_object* v___x_419_; 
if (v_isShared_417_ == 0)
{
v___x_419_ = v___x_416_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_421_; 
v_reuseFailAlloc_421_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v_reuseFailAlloc_421_, 1, v_contextDependent_414_);
v___x_419_ = v_reuseFailAlloc_421_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
uint8_t v_tag_420_; 
lean_ctor_set_uint8(v___x_419_, 0, v___x_411_);
v_tag_420_ = 0;
struct lean_results_1 _res = {v___x_419_, v_tag_420_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_423_; lean_object* v_proof_424_; uint8_t v_contextDependent_425_; lean_object* v___x_427_; uint8_t v_isShared_428_; uint8_t v_isSharedCheck_433_; 
v_e_x27_423_ = lean_ctor_get(v___y_412_, 0);
v_proof_424_ = lean_ctor_get(v___y_412_, 1);
v_contextDependent_425_ = lean_ctor_get_uint8(v___y_412_, sizeof(void*)*2 + 1);
v_isSharedCheck_433_ = !lean_is_exclusive(v___y_412_);
if (v_isSharedCheck_433_ == 0)
{
v___x_427_ = v___y_412_;
v_isShared_428_ = v_isSharedCheck_433_;
goto v_resetjp_426_;
}
else
{
lean_inc(v_proof_424_);
lean_inc(v_e_x27_423_);
lean_dec(v___y_412_);
v___x_427_ = lean_box(0);
v_isShared_428_ = v_isSharedCheck_433_;
goto v_resetjp_426_;
}
v_resetjp_426_:
{
lean_object* v___x_430_; 
if (v_isShared_428_ == 0)
{
v___x_430_ = v___x_427_;
goto v_reusejp_429_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v_e_x27_423_);
lean_ctor_set(v_reuseFailAlloc_432_, 1, v_proof_424_);
lean_ctor_set_uint8(v_reuseFailAlloc_432_, sizeof(void*)*2 + 1, v_contextDependent_425_);
v___x_430_ = v_reuseFailAlloc_432_;
goto v_reusejp_429_;
}
v_reusejp_429_:
{
uint8_t v_tag_431_; 
lean_ctor_set_uint8(v___x_430_, sizeof(void*)*2, v___x_411_);
v_tag_431_ = 0;
struct lean_results_1 _res = {v___x_430_, v_tag_431_};
return _res;
}
}
}
}
else
{
struct lean_results_1 _res = {v___y_412_, v___y_413_};
return _res;
}
}
else
{
uint8_t v___x_434_; lean_object* v___x_435_; uint8_t v_tag_436_; 
lean_dec_ref(v_e_398_);
v___x_434_ = 0;
v___x_435_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_435_, 0, v___x_397_);
lean_ctor_set_uint8(v___x_435_, 1, v___x_434_);
v_tag_436_ = 0;
struct lean_results_1 _res = {v___x_435_, v_tag_436_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___boxed(lean_object* v___x_437_, lean_object* v_e_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_){
_start:
{
uint8_t v___x_168371__boxed_449_; lean_object* v_res_450_; 
v___x_168371__boxed_449_ = lean_unbox(v___x_437_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6(v___x_168371__boxed_449_, v_e_438_, v___y_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_, v___y_444_, v___y_445_, v___y_446_, v___y_447_);
v_res_450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_450_, 0, _res.v0);
}
lean_dec(v___y_447_);
lean_dec_ref(v___y_446_);
lean_dec(v___y_445_);
lean_dec_ref(v___y_444_);
lean_dec(v___y_443_);
lean_dec_ref(v___y_442_);
lean_dec(v___y_441_);
lean_dec_ref(v___y_440_);
lean_dec(v___y_439_);
return v_res_450_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__7(lean_object* v_val_451_, lean_object* v_a_452_, lean_object* v___x_453_, lean_object* v_x_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_){
_start:
{
lean_object* v___y_466_; uint8_t v___y_467_; 
lean_inc_ref(v___y_455_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteSimproc(v_val_451_, v___y_455_, v___y_456_, v___y_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_);
v___y_466_ = _res.v0;
v___y_467_ = _res.v1;
}
if (v___y_467_ == 0)
{
if (lean_obj_tag(v___y_466_) == 0)
{
uint8_t v_done_468_; 
v_done_468_ = lean_ctor_get_uint8(v___y_466_, 0);
if (v_done_468_ == 0)
{
uint8_t v_contextDependent_469_; lean_object* v___y_470_; uint8_t v___y_471_; 
v_contextDependent_469_ = lean_ctor_get_uint8(v___y_466_, 1);
lean_dec_ref_known(v___y_466_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_Theorems_rewrite(v_a_452_, v___x_453_, v___y_455_, v___y_456_, v___y_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_);
v___y_470_ = _res.v0;
v___y_471_ = _res.v1;
}
if (v___y_471_ == 0)
{
uint8_t v___y_473_; 
if (v_contextDependent_469_ == 0)
{
struct lean_results_1 _res = {v___y_470_, v___y_471_};
return _res;
}
else
{
if (lean_obj_tag(v___y_470_) == 0)
{
uint8_t v_contextDependent_476_; 
v_contextDependent_476_ = lean_ctor_get_uint8(v___y_470_, 1);
v___y_473_ = v_contextDependent_476_;
goto v___jp_472_;
}
else
{
uint8_t v_contextDependent_477_; 
v_contextDependent_477_ = lean_ctor_get_uint8(v___y_470_, sizeof(void*)*2 + 1);
v___y_473_ = v_contextDependent_477_;
goto v___jp_472_;
}
}
v___jp_472_:
{
if (v___y_473_ == 0)
{
lean_object* v___x_474_; uint8_t v_tag_475_; 
v___x_474_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v___y_470_);
v_tag_475_ = 0;
struct lean_results_1 _res = {v___x_474_, v_tag_475_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_470_, v___y_471_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_470_, v___y_471_};
return _res;
}
}
else
{
lean_dec_ref(v___y_455_);
lean_dec_ref(v___x_453_);
struct lean_results_1 _res = {v___y_466_, v___y_467_};
return _res;
}
}
else
{
uint8_t v_done_478_; 
v_done_478_ = lean_ctor_get_uint8(v___y_466_, sizeof(void*)*2);
if (v_done_478_ == 0)
{
lean_object* v_e_x27_479_; lean_object* v_proof_480_; uint8_t v_contextDependent_481_; lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_512_; 
v_e_x27_479_ = lean_ctor_get(v___y_466_, 0);
v_proof_480_ = lean_ctor_get(v___y_466_, 1);
v_contextDependent_481_ = lean_ctor_get_uint8(v___y_466_, sizeof(void*)*2 + 1);
v_isSharedCheck_512_ = !lean_is_exclusive(v___y_466_);
if (v_isSharedCheck_512_ == 0)
{
v___x_483_ = v___y_466_;
v_isShared_484_ = v_isSharedCheck_512_;
goto v_resetjp_482_;
}
else
{
lean_inc(v_proof_480_);
lean_inc(v_e_x27_479_);
lean_dec(v___y_466_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_512_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
lean_object* v___y_485_; uint8_t v___y_486_; 
lean_inc_ref(v_e_x27_479_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_Theorems_rewrite(v_a_452_, v___x_453_, v_e_x27_479_, v___y_456_, v___y_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_);
v___y_485_ = _res.v0;
v___y_486_ = _res.v1;
}
if (v___y_486_ == 0)
{
if (lean_obj_tag(v___y_485_) == 0)
{
uint8_t v_done_487_; uint8_t v_contextDependent_488_; uint8_t v___y_490_; 
lean_dec_ref(v___y_455_);
v_done_487_ = lean_ctor_get_uint8(v___y_485_, 0);
v_contextDependent_488_ = lean_ctor_get_uint8(v___y_485_, 1);
lean_dec_ref_known(v___y_485_, 0);
if (v_contextDependent_481_ == 0)
{
v___y_490_ = v_contextDependent_488_;
goto v___jp_489_;
}
else
{
v___y_490_ = v_contextDependent_481_;
goto v___jp_489_;
}
v___jp_489_:
{
lean_object* v___x_492_; 
if (v_isShared_484_ == 0)
{
v___x_492_ = v___x_483_;
goto v_reusejp_491_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v_e_x27_479_);
lean_ctor_set(v_reuseFailAlloc_494_, 1, v_proof_480_);
v___x_492_ = v_reuseFailAlloc_494_;
goto v_reusejp_491_;
}
v_reusejp_491_:
{
uint8_t v_tag_493_; 
lean_ctor_set_uint8(v___x_492_, sizeof(void*)*2, v_done_487_);
lean_ctor_set_uint8(v___x_492_, sizeof(void*)*2 + 1, v___y_490_);
v_tag_493_ = 0;
struct lean_results_1 _res = {v___x_492_, v_tag_493_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_495_; lean_object* v_proof_496_; uint8_t v_done_497_; uint8_t v_contextDependent_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_511_; 
lean_del_object(v___x_483_);
v_e_x27_495_ = lean_ctor_get(v___y_485_, 0);
v_proof_496_ = lean_ctor_get(v___y_485_, 1);
v_done_497_ = lean_ctor_get_uint8(v___y_485_, sizeof(void*)*2);
v_contextDependent_498_ = lean_ctor_get_uint8(v___y_485_, sizeof(void*)*2 + 1);
v_isSharedCheck_511_ = !lean_is_exclusive(v___y_485_);
if (v_isSharedCheck_511_ == 0)
{
v___x_500_ = v___y_485_;
v_isShared_501_ = v_isSharedCheck_511_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_proof_496_);
lean_inc(v_e_x27_495_);
lean_dec(v___y_485_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_511_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v___y_502_; uint8_t v___y_503_; 
lean_inc_ref(v_e_x27_495_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_455_, v_e_x27_479_, v_proof_480_, v_e_x27_495_, v_proof_496_, v___y_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_);
v___y_502_ = _res.v0;
v___y_503_ = _res.v1;
}
if (v___y_503_ == 0)
{
uint8_t v___y_505_; 
if (v_contextDependent_481_ == 0)
{
v___y_505_ = v_contextDependent_498_;
goto v___jp_504_;
}
else
{
v___y_505_ = v_contextDependent_481_;
goto v___jp_504_;
}
v___jp_504_:
{
lean_object* v___x_507_; 
if (v_isShared_501_ == 0)
{
lean_ctor_set(v___x_500_, 1, v___y_502_);
v___x_507_ = v___x_500_;
goto v_reusejp_506_;
}
else
{
lean_object* v_reuseFailAlloc_509_; 
v_reuseFailAlloc_509_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_509_, 0, v_e_x27_495_);
lean_ctor_set(v_reuseFailAlloc_509_, 1, v___y_502_);
lean_ctor_set_uint8(v_reuseFailAlloc_509_, sizeof(void*)*2, v_done_497_);
v___x_507_ = v_reuseFailAlloc_509_;
goto v_reusejp_506_;
}
v_reusejp_506_:
{
uint8_t v_tag_508_; 
lean_ctor_set_uint8(v___x_507_, sizeof(void*)*2 + 1, v___y_505_);
v_tag_508_ = 0;
struct lean_results_1 _res = {v___x_507_, v_tag_508_};
return _res;
}
}
}
else
{
uint8_t v_tag_510_; 
lean_del_object(v___x_500_);
lean_dec_ref(v_e_x27_495_);
v_tag_510_ = 1;
struct lean_results_1 _res = {v___y_502_, v_tag_510_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_483_);
lean_dec_ref(v_proof_480_);
lean_dec_ref(v_e_x27_479_);
lean_dec_ref(v___y_455_);
struct lean_results_1 _res = {v___y_485_, v___y_486_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_455_);
lean_dec_ref(v___x_453_);
struct lean_results_1 _res = {v___y_466_, v___y_467_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_455_);
lean_dec_ref(v___x_453_);
struct lean_results_1 _res = {v___y_466_, v___y_467_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__7___boxed(lean_object* v_val_513_, lean_object* v_a_514_, lean_object* v___x_515_, lean_object* v_x_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_){
_start:
{
lean_object* v_res_528_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__7(v_val_513_, v_a_514_, v___x_515_, v_x_516_, v___y_517_, v___y_518_, v___y_519_, v___y_520_, v___y_521_, v___y_522_, v___y_523_, v___y_524_, v___y_525_, v___y_526_);
v_res_528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_528_, 0, _res.v0);
}
lean_dec(v___y_526_);
lean_dec_ref(v___y_525_);
lean_dec(v___y_524_);
lean_dec_ref(v___y_523_);
lean_dec(v___y_522_);
lean_dec_ref(v___y_521_);
lean_dec(v___y_520_);
lean_dec_ref(v___y_519_);
lean_dec(v___y_518_);
lean_dec_ref(v_a_514_);
lean_dec(v_val_513_);
return v_res_528_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__8(lean_object* v___x_529_, lean_object* v___f_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_){
_start:
{
lean_object* v___x_542_; lean_object* v___y_543_; uint8_t v___y_544_; 
v___x_542_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_EvalGround_0__Lean_Meta_Sym_Simp_evalGroundCore___redArg(v___y_531_, v___x_529_, v___y_535_, v___y_536_, v___y_537_, v___y_538_, v___y_539_, v___y_540_);
v___y_543_ = _res.v0;
v___y_544_ = _res.v1;
}
if (v___y_544_ == 0)
{
if (lean_obj_tag(v___y_543_) == 0)
{
uint8_t v_done_545_; 
v_done_545_ = lean_ctor_get_uint8(v___y_543_, 0);
if (v_done_545_ == 0)
{
uint8_t v_contextDependent_546_; lean_object* v___x_547_; 
v_contextDependent_546_ = lean_ctor_get_uint8(v___y_543_, 1);
lean_dec_ref_known(v___y_543_, 0);
v___x_547_ = lean_apply_12(v___f_530_, v___x_542_, v___y_531_, v___y_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_, v___y_538_, v___y_539_, v___y_540_, lean_box(0));
if (lean_ptr_tag(v___x_547_) == 0)
{
lean_object* v_a_548_; uint8_t v___y_550_; 
v_a_548_ = lean_ctor_get(v___x_547_, 0);
lean_inc(v_a_548_);
if (v_contextDependent_546_ == 0)
{
lean_dec(v_a_548_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_547_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_547_);
lean_dec_ref(v___x_547_);
return _res;
}
else
{
if (lean_obj_tag(v_a_548_) == 0)
{
uint8_t v_contextDependent_553_; 
v_contextDependent_553_ = lean_ctor_get_uint8(v_a_548_, 1);
v___y_550_ = v_contextDependent_553_;
goto v___jp_549_;
}
else
{
uint8_t v_contextDependent_554_; 
v_contextDependent_554_ = lean_ctor_get_uint8(v_a_548_, sizeof(void*)*2 + 1);
v___y_550_ = v_contextDependent_554_;
goto v___jp_549_;
}
}
v___jp_549_:
{
if (v___y_550_ == 0)
{
lean_object* v___x_551_; uint8_t v_tag_552_; 
lean_dec_ref_known(v___x_547_, 1);
v___x_551_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_548_);
v_tag_552_ = 0;
struct lean_results_1 _res = {v___x_551_, v_tag_552_};
return _res;
}
else
{
lean_dec(v_a_548_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_547_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_547_);
lean_dec_ref(v___x_547_);
return _res;
}
}
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_547_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_547_);
lean_dec_ref(v___x_547_);
return _res;
}
}
else
{
lean_dec(v___y_540_);
lean_dec_ref(v___y_539_);
lean_dec(v___y_538_);
lean_dec_ref(v___y_537_);
lean_dec(v___y_536_);
lean_dec_ref(v___y_535_);
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
lean_dec(v___y_532_);
lean_dec_ref(v___y_531_);
lean_dec_ref(v___f_530_);
struct lean_results_1 _res = {v___y_543_, v___y_544_};
return _res;
}
}
else
{
uint8_t v_done_555_; 
v_done_555_ = lean_ctor_get_uint8(v___y_543_, sizeof(void*)*2);
if (v_done_555_ == 0)
{
lean_object* v_e_x27_556_; lean_object* v_proof_557_; uint8_t v_contextDependent_558_; lean_object* v___x_560_; uint8_t v_isShared_561_; uint8_t v_isSharedCheck_589_; 
v_e_x27_556_ = lean_ctor_get(v___y_543_, 0);
v_proof_557_ = lean_ctor_get(v___y_543_, 1);
v_contextDependent_558_ = lean_ctor_get_uint8(v___y_543_, sizeof(void*)*2 + 1);
v_isSharedCheck_589_ = !lean_is_exclusive(v___y_543_);
if (v_isSharedCheck_589_ == 0)
{
v___x_560_ = v___y_543_;
v_isShared_561_ = v_isSharedCheck_589_;
goto v_resetjp_559_;
}
else
{
lean_inc(v_proof_557_);
lean_inc(v_e_x27_556_);
lean_dec(v___y_543_);
v___x_560_ = lean_box(0);
v_isShared_561_ = v_isSharedCheck_589_;
goto v_resetjp_559_;
}
v_resetjp_559_:
{
lean_object* v___x_562_; 
lean_inc(v___y_540_);
lean_inc_ref(v___y_539_);
lean_inc(v___y_538_);
lean_inc_ref(v___y_537_);
lean_inc(v___y_536_);
lean_inc_ref(v___y_535_);
lean_inc_ref(v_e_x27_556_);
v___x_562_ = lean_apply_12(v___f_530_, v___x_542_, v_e_x27_556_, v___y_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_, v___y_538_, v___y_539_, v___y_540_, lean_box(0));
if (lean_ptr_tag(v___x_562_) == 0)
{
lean_object* v_a_563_; 
v_a_563_ = lean_ctor_get(v___x_562_, 0);
lean_inc(v_a_563_);
lean_dec_ref_known(v___x_562_, 1);
if (lean_obj_tag(v_a_563_) == 0)
{
uint8_t v_done_564_; uint8_t v_contextDependent_565_; uint8_t v___y_567_; 
lean_dec(v___y_540_);
lean_dec_ref(v___y_539_);
lean_dec(v___y_538_);
lean_dec_ref(v___y_537_);
lean_dec(v___y_536_);
lean_dec_ref(v___y_535_);
lean_dec_ref(v___y_531_);
v_done_564_ = lean_ctor_get_uint8(v_a_563_, 0);
v_contextDependent_565_ = lean_ctor_get_uint8(v_a_563_, 1);
lean_dec_ref_known(v_a_563_, 0);
if (v_contextDependent_558_ == 0)
{
v___y_567_ = v_contextDependent_565_;
goto v___jp_566_;
}
else
{
v___y_567_ = v_contextDependent_558_;
goto v___jp_566_;
}
v___jp_566_:
{
lean_object* v___x_569_; 
if (v_isShared_561_ == 0)
{
v___x_569_ = v___x_560_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_571_; 
v_reuseFailAlloc_571_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_571_, 0, v_e_x27_556_);
lean_ctor_set(v_reuseFailAlloc_571_, 1, v_proof_557_);
v___x_569_ = v_reuseFailAlloc_571_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
uint8_t v_tag_570_; 
lean_ctor_set_uint8(v___x_569_, sizeof(void*)*2, v_done_564_);
lean_ctor_set_uint8(v___x_569_, sizeof(void*)*2 + 1, v___y_567_);
v_tag_570_ = 0;
struct lean_results_1 _res = {v___x_569_, v_tag_570_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_572_; lean_object* v_proof_573_; uint8_t v_done_574_; uint8_t v_contextDependent_575_; lean_object* v___x_577_; uint8_t v_isShared_578_; uint8_t v_isSharedCheck_588_; 
lean_del_object(v___x_560_);
v_e_x27_572_ = lean_ctor_get(v_a_563_, 0);
v_proof_573_ = lean_ctor_get(v_a_563_, 1);
v_done_574_ = lean_ctor_get_uint8(v_a_563_, sizeof(void*)*2);
v_contextDependent_575_ = lean_ctor_get_uint8(v_a_563_, sizeof(void*)*2 + 1);
v_isSharedCheck_588_ = !lean_is_exclusive(v_a_563_);
if (v_isSharedCheck_588_ == 0)
{
v___x_577_ = v_a_563_;
v_isShared_578_ = v_isSharedCheck_588_;
goto v_resetjp_576_;
}
else
{
lean_inc(v_proof_573_);
lean_inc(v_e_x27_572_);
lean_dec(v_a_563_);
v___x_577_ = lean_box(0);
v_isShared_578_ = v_isSharedCheck_588_;
goto v_resetjp_576_;
}
v_resetjp_576_:
{
lean_object* v___y_579_; uint8_t v___y_580_; 
lean_inc_ref(v_e_x27_572_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_531_, v_e_x27_556_, v_proof_557_, v_e_x27_572_, v_proof_573_, v___y_535_, v___y_536_, v___y_537_, v___y_538_, v___y_539_, v___y_540_);
v___y_579_ = _res.v0;
v___y_580_ = _res.v1;
}
lean_dec(v___y_540_);
lean_dec_ref(v___y_539_);
lean_dec(v___y_538_);
lean_dec_ref(v___y_537_);
lean_dec(v___y_536_);
lean_dec_ref(v___y_535_);
if (v___y_580_ == 0)
{
uint8_t v___y_582_; 
if (v_contextDependent_558_ == 0)
{
v___y_582_ = v_contextDependent_575_;
goto v___jp_581_;
}
else
{
v___y_582_ = v_contextDependent_558_;
goto v___jp_581_;
}
v___jp_581_:
{
lean_object* v___x_584_; 
if (v_isShared_578_ == 0)
{
lean_ctor_set(v___x_577_, 1, v___y_579_);
v___x_584_ = v___x_577_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_586_; 
v_reuseFailAlloc_586_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_586_, 0, v_e_x27_572_);
lean_ctor_set(v_reuseFailAlloc_586_, 1, v___y_579_);
lean_ctor_set_uint8(v_reuseFailAlloc_586_, sizeof(void*)*2, v_done_574_);
v___x_584_ = v_reuseFailAlloc_586_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
uint8_t v_tag_585_; 
lean_ctor_set_uint8(v___x_584_, sizeof(void*)*2 + 1, v___y_582_);
v_tag_585_ = 0;
struct lean_results_1 _res = {v___x_584_, v_tag_585_};
return _res;
}
}
}
else
{
uint8_t v_tag_587_; 
lean_del_object(v___x_577_);
lean_dec_ref(v_e_x27_572_);
v_tag_587_ = 1;
struct lean_results_1 _res = {v___y_579_, v_tag_587_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_560_);
lean_dec_ref(v_proof_557_);
lean_dec_ref(v_e_x27_556_);
lean_dec(v___y_540_);
lean_dec_ref(v___y_539_);
lean_dec(v___y_538_);
lean_dec_ref(v___y_537_);
lean_dec(v___y_536_);
lean_dec_ref(v___y_535_);
lean_dec_ref(v___y_531_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_562_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_562_);
lean_dec_ref(v___x_562_);
return _res;
}
}
}
else
{
lean_dec(v___y_540_);
lean_dec_ref(v___y_539_);
lean_dec(v___y_538_);
lean_dec_ref(v___y_537_);
lean_dec(v___y_536_);
lean_dec_ref(v___y_535_);
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
lean_dec(v___y_532_);
lean_dec_ref(v___y_531_);
lean_dec_ref(v___f_530_);
struct lean_results_1 _res = {v___y_543_, v___y_544_};
return _res;
}
}
}
else
{
lean_dec(v___y_540_);
lean_dec_ref(v___y_539_);
lean_dec(v___y_538_);
lean_dec_ref(v___y_537_);
lean_dec(v___y_536_);
lean_dec_ref(v___y_535_);
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
lean_dec(v___y_532_);
lean_dec_ref(v___y_531_);
lean_dec_ref(v___f_530_);
struct lean_results_1 _res = {v___y_543_, v___y_544_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__8___boxed(lean_object* v___x_590_, lean_object* v___f_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
lean_object* v_res_603_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__8(v___x_590_, v___f_591_, v___y_592_, v___y_593_, v___y_594_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_);
v_res_603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_603_, 0, _res.v0);
}
lean_dec_ref(v___x_590_);
return v_res_603_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__9(lean_object* v___x_604_, lean_object* v___f_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_){
_start:
{
lean_object* v___x_617_; lean_object* v___y_618_; uint8_t v___y_619_; 
v___x_617_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_evalGround___redArg(v___x_604_, v___y_606_, v___y_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_);
v___y_618_ = _res.v0;
v___y_619_ = _res.v1;
}
if (v___y_619_ == 0)
{
if (lean_obj_tag(v___y_618_) == 0)
{
uint8_t v_done_620_; 
v_done_620_ = lean_ctor_get_uint8(v___y_618_, 0);
if (v_done_620_ == 0)
{
lean_object* v___x_621_; 
lean_dec_ref_known(v___y_618_, 0);
v___x_621_ = lean_apply_12(v___f_605_, v___x_617_, v___y_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_621_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_621_);
lean_dec_ref(v___x_621_);
return _res;
}
else
{
lean_dec(v___y_615_);
lean_dec_ref(v___y_614_);
lean_dec(v___y_613_);
lean_dec_ref(v___y_612_);
lean_dec(v___y_611_);
lean_dec_ref(v___y_610_);
lean_dec(v___y_609_);
lean_dec_ref(v___y_608_);
lean_dec(v___y_607_);
lean_dec_ref(v___y_606_);
lean_dec_ref(v___f_605_);
struct lean_results_1 _res = {v___y_618_, v___y_619_};
return _res;
}
}
else
{
uint8_t v_done_622_; 
lean_dec_ref(v___y_606_);
v_done_622_ = lean_ctor_get_uint8(v___y_618_, sizeof(void*)*1);
if (v_done_622_ == 0)
{
lean_object* v_e_x27_623_; lean_object* v___x_625_; uint8_t v_isShared_626_; uint8_t v_isSharedCheck_634_; 
v_e_x27_623_ = lean_ctor_get(v___y_618_, 0);
v_isSharedCheck_634_ = !lean_is_exclusive(v___y_618_);
if (v_isSharedCheck_634_ == 0)
{
v___x_625_ = v___y_618_;
v_isShared_626_ = v_isSharedCheck_634_;
goto v_resetjp_624_;
}
else
{
lean_inc(v_e_x27_623_);
lean_dec(v___y_618_);
v___x_625_ = lean_box(0);
v_isShared_626_ = v_isSharedCheck_634_;
goto v_resetjp_624_;
}
v_resetjp_624_:
{
lean_object* v___x_627_; 
lean_inc_ref(v_e_x27_623_);
v___x_627_ = lean_apply_12(v___f_605_, v___x_617_, v_e_x27_623_, v___y_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_, lean_box(0));
if (lean_ptr_tag(v___x_627_) == 0)
{
lean_object* v_a_628_; 
v_a_628_ = lean_ctor_get(v___x_627_, 0);
lean_inc(v_a_628_);
if (lean_obj_tag(v_a_628_) == 0)
{
uint8_t v_done_629_; lean_object* v___x_631_; 
lean_dec_ref_known(v___x_627_, 1);
v_done_629_ = lean_ctor_get_uint8(v_a_628_, 0);
lean_dec_ref_known(v_a_628_, 0);
if (v_isShared_626_ == 0)
{
v___x_631_ = v___x_625_;
goto v_reusejp_630_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v_e_x27_623_);
v___x_631_ = v_reuseFailAlloc_633_;
goto v_reusejp_630_;
}
v_reusejp_630_:
{
uint8_t v_tag_632_; 
lean_ctor_set_uint8(v___x_631_, sizeof(void*)*1, v_done_629_);
v_tag_632_ = 0;
struct lean_results_1 _res = {v___x_631_, v_tag_632_};
return _res;
}
}
else
{
lean_dec_ref_known(v_a_628_, 1);
lean_del_object(v___x_625_);
lean_dec_ref(v_e_x27_623_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_627_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_627_);
lean_dec_ref(v___x_627_);
return _res;
}
}
else
{
lean_del_object(v___x_625_);
lean_dec_ref(v_e_x27_623_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_627_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_627_);
lean_dec_ref(v___x_627_);
return _res;
}
}
}
else
{
lean_dec(v___y_615_);
lean_dec_ref(v___y_614_);
lean_dec(v___y_613_);
lean_dec_ref(v___y_612_);
lean_dec(v___y_611_);
lean_dec_ref(v___y_610_);
lean_dec(v___y_609_);
lean_dec_ref(v___y_608_);
lean_dec(v___y_607_);
lean_dec_ref(v___f_605_);
struct lean_results_1 _res = {v___y_618_, v___y_619_};
return _res;
}
}
}
else
{
lean_dec(v___y_615_);
lean_dec_ref(v___y_614_);
lean_dec(v___y_613_);
lean_dec_ref(v___y_612_);
lean_dec(v___y_611_);
lean_dec_ref(v___y_610_);
lean_dec(v___y_609_);
lean_dec_ref(v___y_608_);
lean_dec(v___y_607_);
lean_dec_ref(v___y_606_);
lean_dec_ref(v___f_605_);
struct lean_results_1 _res = {v___y_618_, v___y_619_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__9___boxed(lean_object* v___x_635_, lean_object* v___f_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_){
_start:
{
lean_object* v_res_648_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__9(v___x_635_, v___f_636_, v___y_637_, v___y_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_, v___y_643_, v___y_644_, v___y_645_, v___y_646_);
v_res_648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_648_, 0, _res.v0);
}
lean_dec_ref(v___x_635_);
return v_res_648_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___redArg(lean_object* v_x_649_){
_start:
{
if (lean_ptr_tag(v_x_649_) == 0)
{
lean_object* v_a_651_; uint8_t v_tag_652_; 
v_a_651_ = lean_ctor_get(v_x_649_, 0);
v_tag_652_ = 1;
lean_inc(v_a_651_);
struct lean_results_1 _res = {v_a_651_, v_tag_652_};
return _res;
}
else
{
lean_object* v_a_653_; uint8_t v_tag_654_; 
v_a_653_ = lean_ctor_get(v_x_649_, 0);
v_tag_654_ = 0;
lean_inc(v_a_653_);
struct lean_results_1 _res = {v_a_653_, v_tag_654_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___redArg___boxed(lean_object* v_x_655_, lean_object* v___y_656_){
_start:
{
lean_object* v_res_657_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___redArg(v_x_655_);
v_res_657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_657_, 0, _res.v0);
}
lean_dec_ref(v_x_655_);
return v_res_657_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__8(lean_object* v_e_658_){
_start:
{
if (lean_ptr_tag(v_e_658_) == 0)
{
uint8_t v___x_659_; 
v___x_659_ = 2;
return v___x_659_;
}
else
{
uint8_t v___x_660_; 
v___x_660_ = 0;
return v___x_660_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__8___boxed(lean_object* v_e_661_){
_start:
{
uint8_t v_res_662_; lean_object* v_r_663_; 
v_res_662_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__8(v_e_661_);
lean_dec_ref(v_e_661_);
v_r_663_ = lean_box(v_res_662_);
return v_r_663_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1_spec__1(lean_object* v_msgData_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_){
_start:
{
lean_object* v___x_670_; lean_object* v_env_671_; uint8_t v___x_672_; lean_object* v_env_673_; lean_object* v___x_674_; lean_object* v_toCold_675_; lean_object* v_mctx_676_; lean_object* v_lctx_677_; lean_object* v_options_678_; lean_object* v___x_679_; lean_object* v___x_680_; uint8_t v_tag_681_; 
v___x_670_ = lean_st_ref_get(v___y_668_);
v_env_671_ = lean_ctor_get(v___x_670_, 0);
lean_inc_ref(v_env_671_);
lean_dec(v___x_670_);
v___x_672_ = 0;
v_env_673_ = l_Lean_Environment_setRecordingDeps(v_env_671_, v___x_672_);
v___x_674_ = lean_st_ref_get(v___y_666_);
v_toCold_675_ = lean_ctor_get(v___y_667_, 0);
v_mctx_676_ = lean_ctor_get(v___x_674_, 0);
lean_inc_ref(v_mctx_676_);
lean_dec(v___x_674_);
v_lctx_677_ = lean_ctor_get(v___y_665_, 2);
v_options_678_ = lean_ctor_get(v_toCold_675_, 2);
lean_inc_ref(v_options_678_);
lean_inc_ref(v_lctx_677_);
v___x_679_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_679_, 0, v_env_673_);
lean_ctor_set(v___x_679_, 1, v_mctx_676_);
lean_ctor_set(v___x_679_, 2, v_lctx_677_);
lean_ctor_set(v___x_679_, 3, v_options_678_);
v___x_680_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_680_, 0, v___x_679_);
lean_ctor_set(v___x_680_, 1, v_msgData_664_);
v_tag_681_ = 0;
struct lean_results_1 _res = {v___x_680_, v_tag_681_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1_spec__1___boxed(lean_object* v_msgData_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_){
_start:
{
lean_object* v_res_688_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1_spec__1(v_msgData_682_, v___y_683_, v___y_684_, v___y_685_, v___y_686_);
v_res_688_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_688_, 0, _res.v0);
}
lean_dec(v___y_686_);
lean_dec_ref(v___y_685_);
lean_dec(v___y_684_);
lean_dec_ref(v___y_683_);
return v_res_688_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6_spec__7(size_t v_sz_689_, size_t v_i_690_, lean_object* v_bs_691_){
_start:
{
uint8_t v___x_692_; 
v___x_692_ = lean_usize_dec_lt(v_i_690_, v_sz_689_);
if (v___x_692_ == 0)
{
return v_bs_691_;
}
else
{
lean_object* v_v_693_; lean_object* v_msg_694_; lean_object* v___x_695_; lean_object* v_bs_x27_696_; size_t v___x_697_; size_t v___x_698_; lean_object* v___x_699_; 
v_v_693_ = lean_array_uget_borrowed(v_bs_691_, v_i_690_);
v_msg_694_ = lean_ctor_get(v_v_693_, 1);
lean_inc_ref(v_msg_694_);
v___x_695_ = lean_unsigned_to_nat(0u);
v_bs_x27_696_ = lean_array_uset(v_bs_691_, v_i_690_, v___x_695_);
v___x_697_ = ((size_t)1ULL);
v___x_698_ = lean_usize_add(v_i_690_, v___x_697_);
v___x_699_ = lean_array_uset(v_bs_x27_696_, v_i_690_, v_msg_694_);
v_i_690_ = v___x_698_;
v_bs_691_ = v___x_699_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6_spec__7___boxed(lean_object* v_sz_701_, lean_object* v_i_702_, lean_object* v_bs_703_){
_start:
{
size_t v_sz_boxed_704_; size_t v_i_boxed_705_; lean_object* v_res_706_; 
v_sz_boxed_704_ = lean_unbox_usize(v_sz_701_);
lean_dec(v_sz_701_);
v_i_boxed_705_ = lean_unbox_usize(v_i_702_);
lean_dec(v_i_702_);
v_res_706_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6_spec__7(v_sz_boxed_704_, v_i_boxed_705_, v_bs_703_);
return v_res_706_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___redArg(lean_object* v_oldTraces_707_, lean_object* v_data_708_, lean_object* v_ref_709_, lean_object* v_msg_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_){
_start:
{
lean_object* v_toCold_716_; lean_object* v_currRecDepth_717_; lean_object* v_ref_718_; uint16_t v_optionFlags_719_; uint8_t v_suppressElabErrors_720_; uint8_t v_checkDeprecated_721_; uint8_t v_isRecordingDeps_722_; lean_object* v_ref_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v_traceState_726_; lean_object* v_traces_727_; lean_object* v___x_728_; size_t v_sz_729_; size_t v___x_730_; lean_object* v___x_731_; lean_object* v_msg_732_; lean_object* v___y_733_; uint8_t v___y_734_; lean_object* v___x_735_; lean_object* v_traceState_736_; lean_object* v_env_737_; lean_object* v_nextMacroScope_738_; lean_object* v_ngen_739_; lean_object* v_auxDeclNGen_740_; lean_object* v_cache_741_; lean_object* v_recordedDeps_742_; lean_object* v_messages_743_; lean_object* v_infoState_744_; lean_object* v_snapshotTasks_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_766_; 
v_toCold_716_ = lean_ctor_get(v___y_713_, 0);
v_currRecDepth_717_ = lean_ctor_get(v___y_713_, 1);
v_ref_718_ = lean_ctor_get(v___y_713_, 2);
v_optionFlags_719_ = lean_ctor_get_uint16(v___y_713_, sizeof(void*)*3);
v_suppressElabErrors_720_ = lean_ctor_get_uint8(v___y_713_, sizeof(void*)*3 + 2);
v_checkDeprecated_721_ = lean_ctor_get_uint8(v___y_713_, sizeof(void*)*3 + 3);
v_isRecordingDeps_722_ = lean_ctor_get_uint8(v___y_713_, sizeof(void*)*3 + 4);
v_ref_723_ = l_Lean_replaceRef(v_ref_709_, v_ref_718_);
lean_inc(v_currRecDepth_717_);
lean_inc_ref(v_toCold_716_);
v___x_724_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_724_, 0, v_toCold_716_);
lean_ctor_set(v___x_724_, 1, v_currRecDepth_717_);
lean_ctor_set(v___x_724_, 2, v_ref_723_);
lean_ctor_set_uint16(v___x_724_, sizeof(void*)*3, v_optionFlags_719_);
lean_ctor_set_uint8(v___x_724_, sizeof(void*)*3 + 2, v_suppressElabErrors_720_);
lean_ctor_set_uint8(v___x_724_, sizeof(void*)*3 + 3, v_checkDeprecated_721_);
lean_ctor_set_uint8(v___x_724_, sizeof(void*)*3 + 4, v_isRecordingDeps_722_);
v___x_725_ = lean_st_ref_get(v___y_714_);
v_traceState_726_ = lean_ctor_get(v___x_725_, 4);
lean_inc_ref(v_traceState_726_);
lean_dec(v___x_725_);
v_traces_727_ = lean_ctor_get(v_traceState_726_, 0);
lean_inc_ref(v_traces_727_);
lean_dec_ref(v_traceState_726_);
v___x_728_ = l_Lean_PersistentArray_toArray___redArg(v_traces_727_);
lean_dec_ref(v_traces_727_);
v_sz_729_ = lean_array_size(v___x_728_);
v___x_730_ = ((size_t)0ULL);
v___x_731_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6_spec__7(v_sz_729_, v___x_730_, v___x_728_);
v_msg_732_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_732_, 0, v_data_708_);
lean_ctor_set(v_msg_732_, 1, v_msg_710_);
lean_ctor_set(v_msg_732_, 2, v___x_731_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1_spec__1(v_msg_732_, v___y_711_, v___y_712_, v___x_724_, v___y_714_);
v___y_733_ = _res.v0;
v___y_734_ = _res.v1;
}
lean_dec_ref_known(v___x_724_, 3);
v___x_735_ = lean_st_ref_take(v___y_714_);
v_traceState_736_ = lean_ctor_get(v___x_735_, 4);
v_env_737_ = lean_ctor_get(v___x_735_, 0);
v_nextMacroScope_738_ = lean_ctor_get(v___x_735_, 1);
v_ngen_739_ = lean_ctor_get(v___x_735_, 2);
v_auxDeclNGen_740_ = lean_ctor_get(v___x_735_, 3);
v_cache_741_ = lean_ctor_get(v___x_735_, 5);
v_recordedDeps_742_ = lean_ctor_get(v___x_735_, 6);
v_messages_743_ = lean_ctor_get(v___x_735_, 7);
v_infoState_744_ = lean_ctor_get(v___x_735_, 8);
v_snapshotTasks_745_ = lean_ctor_get(v___x_735_, 9);
v_isSharedCheck_766_ = !lean_is_exclusive(v___x_735_);
if (v_isSharedCheck_766_ == 0)
{
v___x_747_ = v___x_735_;
v_isShared_748_ = v_isSharedCheck_766_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_snapshotTasks_745_);
lean_inc(v_infoState_744_);
lean_inc(v_messages_743_);
lean_inc(v_recordedDeps_742_);
lean_inc(v_cache_741_);
lean_inc(v_traceState_736_);
lean_inc(v_auxDeclNGen_740_);
lean_inc(v_ngen_739_);
lean_inc(v_nextMacroScope_738_);
lean_inc(v_env_737_);
lean_dec(v___x_735_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_766_;
goto v_resetjp_746_;
}
v_resetjp_746_:
{
uint64_t v_tid_749_; lean_object* v___x_751_; uint8_t v_isShared_752_; uint8_t v_isSharedCheck_764_; 
v_tid_749_ = lean_ctor_get_uint64(v_traceState_736_, sizeof(void*)*1);
v_isSharedCheck_764_ = !lean_is_exclusive(v_traceState_736_);
if (v_isSharedCheck_764_ == 0)
{
lean_object* v_unused_765_; 
v_unused_765_ = lean_ctor_get(v_traceState_736_, 0);
lean_dec(v_unused_765_);
v___x_751_ = v_traceState_736_;
v_isShared_752_ = v_isSharedCheck_764_;
goto v_resetjp_750_;
}
else
{
lean_dec(v_traceState_736_);
v___x_751_ = lean_box(0);
v_isShared_752_ = v_isSharedCheck_764_;
goto v_resetjp_750_;
}
v_resetjp_750_:
{
lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_757_; 
v___x_753_ = lean_box(0);
v___x_754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_754_, 0, v_ref_709_);
lean_ctor_set(v___x_754_, 1, v___y_733_);
v___x_755_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_707_, v___x_754_);
if (v_isShared_752_ == 0)
{
lean_ctor_set(v___x_751_, 0, v___x_755_);
v___x_757_ = v___x_751_;
goto v_reusejp_756_;
}
else
{
lean_object* v_reuseFailAlloc_763_; 
v_reuseFailAlloc_763_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_763_, 0, v___x_755_);
lean_ctor_set_uint64(v_reuseFailAlloc_763_, sizeof(void*)*1, v_tid_749_);
v___x_757_ = v_reuseFailAlloc_763_;
goto v_reusejp_756_;
}
v_reusejp_756_:
{
lean_object* v___x_759_; 
if (v_isShared_748_ == 0)
{
lean_ctor_set(v___x_747_, 4, v___x_757_);
v___x_759_ = v___x_747_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v_env_737_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v_nextMacroScope_738_);
lean_ctor_set(v_reuseFailAlloc_762_, 2, v_ngen_739_);
lean_ctor_set(v_reuseFailAlloc_762_, 3, v_auxDeclNGen_740_);
lean_ctor_set(v_reuseFailAlloc_762_, 4, v___x_757_);
lean_ctor_set(v_reuseFailAlloc_762_, 5, v_cache_741_);
lean_ctor_set(v_reuseFailAlloc_762_, 6, v_recordedDeps_742_);
lean_ctor_set(v_reuseFailAlloc_762_, 7, v_messages_743_);
lean_ctor_set(v_reuseFailAlloc_762_, 8, v_infoState_744_);
lean_ctor_set(v_reuseFailAlloc_762_, 9, v_snapshotTasks_745_);
v___x_759_ = v_reuseFailAlloc_762_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
lean_object* v___x_760_; uint8_t v_tag_761_; 
v___x_760_ = lean_st_ref_put(v___y_714_, v___x_759_);
v_tag_761_ = 0;
struct lean_results_1 _res = {v___x_753_, v_tag_761_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___redArg___boxed(lean_object* v_oldTraces_767_, lean_object* v_data_768_, lean_object* v_ref_769_, lean_object* v_msg_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_){
_start:
{
lean_object* v_res_776_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___redArg(v_oldTraces_767_, v_data_768_, v_ref_769_, v_msg_770_, v___y_771_, v___y_772_, v___y_773_, v___y_774_);
v_res_776_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_776_, 0, _res.v0);
}
lean_dec(v___y_774_);
lean_dec_ref(v___y_773_);
lean_dec(v___y_772_);
lean_dec_ref(v___y_771_);
return v_res_776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__9(lean_object* v_opts_777_, lean_object* v_opt_778_){
_start:
{
lean_object* v_name_779_; lean_object* v_defValue_780_; lean_object* v_map_781_; lean_object* v___x_782_; 
v_name_779_ = lean_ctor_get(v_opt_778_, 0);
v_defValue_780_ = lean_ctor_get(v_opt_778_, 1);
v_map_781_ = lean_ctor_get(v_opts_777_, 0);
v___x_782_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_781_, v_name_779_);
if (!lean_is_scalar(v___x_782_))
{
lean_object* v_val_783_; 
v_val_783_ = lean_ctor_get(v___x_782_, 0);
lean_inc(v_val_783_);
lean_dec_ref_known(v___x_782_, 1);
if (lean_obj_tag(v_val_783_) == 3)
{
lean_object* v_v_784_; 
v_v_784_ = lean_ctor_get(v_val_783_, 0);
lean_inc(v_v_784_);
lean_dec_ref_known(v_val_783_, 1);
return v_v_784_;
}
else
{
lean_dec(v_val_783_);
lean_inc(v_defValue_780_);
return v_defValue_780_;
}
}
else
{
lean_inc(v_defValue_780_);
return v_defValue_780_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__9___boxed(lean_object* v_opts_785_, lean_object* v_opt_786_){
_start:
{
lean_object* v_res_787_; 
v_res_787_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__9(v_opts_785_, v_opt_786_);
lean_dec_ref(v_opt_786_);
lean_dec_ref(v_opts_785_);
return v_res_787_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__1(void){
_start:
{
lean_object* v___x_789_; lean_object* v___x_790_; 
v___x_789_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__0));
v___x_790_ = l_Lean_stringToMessageData(v___x_789_);
return v___x_790_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5(lean_object* v_cls_791_, uint8_t v_collapsed_792_, lean_object* v_tag_793_, lean_object* v_opts_794_, uint8_t v_clsEnabled_795_, lean_object* v_oldTraces_796_, lean_object* v_msg_797_, lean_object* v_resStartStop_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_){
_start:
{
lean_object* v_fst_811_; lean_object* v_snd_812_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v_data_816_; lean_object* v_fst_821_; lean_object* v_snd_822_; lean_object* v___x_823_; uint8_t v___x_824_; lean_object* v___y_826_; lean_object* v_a_827_; uint8_t v___y_842_; double v___y_875_; 
v_fst_811_ = lean_ctor_get(v_resStartStop_798_, 0);
lean_inc(v_fst_811_);
v_snd_812_ = lean_ctor_get(v_resStartStop_798_, 1);
lean_inc(v_snd_812_);
lean_dec_ref(v_resStartStop_798_);
v_fst_821_ = lean_ctor_get(v_snd_812_, 0);
lean_inc(v_fst_821_);
v_snd_822_ = lean_ctor_get(v_snd_812_, 1);
lean_inc(v_snd_822_);
lean_dec(v_snd_812_);
v___x_823_ = l_Lean_trace_profiler;
v___x_824_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__4(v_opts_794_, v___x_823_);
if (v___x_824_ == 0)
{
v___y_842_ = v___x_824_;
goto v___jp_841_;
}
else
{
lean_object* v___x_880_; uint8_t v___x_881_; 
v___x_880_ = l_Lean_trace_profiler_useHeartbeats;
v___x_881_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__4(v_opts_794_, v___x_880_);
if (v___x_881_ == 0)
{
lean_object* v___x_882_; lean_object* v___x_883_; double v___x_884_; double v___x_885_; double v___x_886_; 
v___x_882_ = l_Lean_trace_profiler_threshold;
v___x_883_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__9(v_opts_794_, v___x_882_);
v___x_884_ = lean_float_of_nat(v___x_883_);
lean_dec(v___x_883_);
v___x_885_ = lean_float_of_bits(4652007308841189376ULL);
v___x_886_ = lean_float_div(v___x_884_, v___x_885_);
v___y_875_ = v___x_886_;
goto v___jp_874_;
}
else
{
lean_object* v___x_887_; lean_object* v___x_888_; double v___x_889_; 
v___x_887_ = l_Lean_trace_profiler_threshold;
v___x_888_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__9(v_opts_794_, v___x_887_);
v___x_889_ = lean_float_of_nat(v___x_888_);
lean_dec(v___x_888_);
v___y_875_ = v___x_889_;
goto v___jp_874_;
}
}
v___jp_813_:
{
lean_object* v___y_817_; uint8_t v___y_818_; 
lean_inc(v___y_815_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___redArg(v_oldTraces_796_, v_data_816_, v___y_815_, v___y_814_, v___y_806_, v___y_807_, v___y_808_, v___y_809_);
v___y_817_ = _res.v0;
v___y_818_ = _res.v1;
}
if (v___y_818_ == 0)
{
lean_object* v___y_819_; uint8_t v___y_820_; 
lean_dec(v___y_817_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___redArg(v_fst_811_);
v___y_819_ = _res.v0;
v___y_820_ = _res.v1;
}
lean_dec(v_fst_811_);
struct lean_results_1 _res = {v___y_819_, v___y_820_};
return _res;
}
else
{
lean_dec(v_fst_811_);
struct lean_results_1 _res = {v___y_817_, v___y_818_};
return _res;
}
}
v___jp_825_:
{
uint8_t v_result_828_; lean_object* v___x_829_; lean_object* v___x_830_; double v___x_831_; lean_object* v_data_832_; 
v_result_828_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__8(v_fst_811_);
v___x_829_ = lean_box(v_result_828_);
v___x_830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_830_, 0, v___x_829_);
v___x_831_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_793_);
lean_inc_ref(v___x_830_);
lean_inc(v_cls_791_);
v_data_832_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_832_, 0, v_cls_791_);
lean_ctor_set(v_data_832_, 1, v___x_830_);
lean_ctor_set(v_data_832_, 2, v_tag_793_);
lean_ctor_set_float(v_data_832_, sizeof(void*)*3, v___x_831_);
lean_ctor_set_float(v_data_832_, sizeof(void*)*3 + 8, v___x_831_);
lean_ctor_set_uint8(v_data_832_, sizeof(void*)*3 + 16, v_collapsed_792_);
if (v___x_824_ == 0)
{
lean_dec_ref_known(v___x_830_, 1);
lean_dec(v_snd_822_);
lean_dec(v_fst_821_);
lean_dec_ref(v_tag_793_);
lean_dec(v_cls_791_);
v___y_814_ = v_a_827_;
v___y_815_ = v___y_826_;
v_data_816_ = v_data_832_;
goto v___jp_813_;
}
else
{
lean_object* v_data_833_; double v___x_834_; double v___x_835_; 
lean_dec_ref_known(v_data_832_, 3);
v_data_833_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_833_, 0, v_cls_791_);
lean_ctor_set(v_data_833_, 1, v___x_830_);
lean_ctor_set(v_data_833_, 2, v_tag_793_);
v___x_834_ = lean_unbox_float(v_fst_821_);
lean_dec(v_fst_821_);
lean_ctor_set_float(v_data_833_, sizeof(void*)*3, v___x_834_);
v___x_835_ = lean_unbox_float(v_snd_822_);
lean_dec(v_snd_822_);
lean_ctor_set_float(v_data_833_, sizeof(void*)*3 + 8, v___x_835_);
lean_ctor_set_uint8(v_data_833_, sizeof(void*)*3 + 16, v_collapsed_792_);
v___y_814_ = v_a_827_;
v___y_815_ = v___y_826_;
v_data_816_ = v_data_833_;
goto v___jp_813_;
}
}
v___jp_836_:
{
lean_object* v_ref_837_; lean_object* v___x_838_; 
v_ref_837_ = lean_ctor_get(v___y_808_, 2);
lean_inc(v___y_809_);
lean_inc_ref(v___y_808_);
lean_inc(v___y_807_);
lean_inc_ref(v___y_806_);
lean_inc(v___y_805_);
lean_inc_ref(v___y_804_);
lean_inc(v___y_803_);
lean_inc_ref(v___y_802_);
lean_inc(v___y_801_);
lean_inc(v___y_800_);
lean_inc_ref(v___y_799_);
lean_inc(v_fst_811_);
v___x_838_ = lean_apply_13(v_msg_797_, v_fst_811_, v___y_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_, v___y_809_, lean_box(0));
if (lean_ptr_tag(v___x_838_) == 0)
{
lean_object* v_a_839_; 
v_a_839_ = lean_ctor_get(v___x_838_, 0);
lean_inc(v_a_839_);
lean_dec_ref_known(v___x_838_, 1);
v___y_826_ = v_ref_837_;
v_a_827_ = v_a_839_;
goto v___jp_825_;
}
else
{
lean_object* v___x_840_; 
lean_dec_ref_known(v___x_838_, 1);
v___x_840_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__1);
v___y_826_ = v_ref_837_;
v_a_827_ = v___x_840_;
goto v___jp_825_;
}
}
v___jp_841_:
{
if (v_clsEnabled_795_ == 0)
{
if (v___y_842_ == 0)
{
lean_object* v___x_843_; lean_object* v_traceState_844_; lean_object* v_env_845_; lean_object* v_nextMacroScope_846_; lean_object* v_ngen_847_; lean_object* v_auxDeclNGen_848_; lean_object* v_cache_849_; lean_object* v_recordedDeps_850_; lean_object* v_messages_851_; lean_object* v_infoState_852_; lean_object* v_snapshotTasks_853_; lean_object* v___x_855_; uint8_t v_isShared_856_; uint8_t v_isSharedCheck_873_; 
lean_dec(v_snd_822_);
lean_dec(v_fst_821_);
lean_dec_ref(v_msg_797_);
lean_dec_ref(v_tag_793_);
lean_dec(v_cls_791_);
v___x_843_ = lean_st_ref_take(v___y_809_);
v_traceState_844_ = lean_ctor_get(v___x_843_, 4);
v_env_845_ = lean_ctor_get(v___x_843_, 0);
v_nextMacroScope_846_ = lean_ctor_get(v___x_843_, 1);
v_ngen_847_ = lean_ctor_get(v___x_843_, 2);
v_auxDeclNGen_848_ = lean_ctor_get(v___x_843_, 3);
v_cache_849_ = lean_ctor_get(v___x_843_, 5);
v_recordedDeps_850_ = lean_ctor_get(v___x_843_, 6);
v_messages_851_ = lean_ctor_get(v___x_843_, 7);
v_infoState_852_ = lean_ctor_get(v___x_843_, 8);
v_snapshotTasks_853_ = lean_ctor_get(v___x_843_, 9);
v_isSharedCheck_873_ = !lean_is_exclusive(v___x_843_);
if (v_isSharedCheck_873_ == 0)
{
v___x_855_ = v___x_843_;
v_isShared_856_ = v_isSharedCheck_873_;
goto v_resetjp_854_;
}
else
{
lean_inc(v_snapshotTasks_853_);
lean_inc(v_infoState_852_);
lean_inc(v_messages_851_);
lean_inc(v_recordedDeps_850_);
lean_inc(v_cache_849_);
lean_inc(v_traceState_844_);
lean_inc(v_auxDeclNGen_848_);
lean_inc(v_ngen_847_);
lean_inc(v_nextMacroScope_846_);
lean_inc(v_env_845_);
lean_dec(v___x_843_);
v___x_855_ = lean_box(0);
v_isShared_856_ = v_isSharedCheck_873_;
goto v_resetjp_854_;
}
v_resetjp_854_:
{
uint64_t v_tid_857_; lean_object* v_traces_858_; lean_object* v___x_860_; uint8_t v_isShared_861_; uint8_t v_isSharedCheck_872_; 
v_tid_857_ = lean_ctor_get_uint64(v_traceState_844_, sizeof(void*)*1);
v_traces_858_ = lean_ctor_get(v_traceState_844_, 0);
v_isSharedCheck_872_ = !lean_is_exclusive(v_traceState_844_);
if (v_isSharedCheck_872_ == 0)
{
v___x_860_ = v_traceState_844_;
v_isShared_861_ = v_isSharedCheck_872_;
goto v_resetjp_859_;
}
else
{
lean_inc(v_traces_858_);
lean_dec(v_traceState_844_);
v___x_860_ = lean_box(0);
v_isShared_861_ = v_isSharedCheck_872_;
goto v_resetjp_859_;
}
v_resetjp_859_:
{
lean_object* v___x_862_; lean_object* v___x_864_; 
v___x_862_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_796_, v_traces_858_);
lean_dec_ref(v_traces_858_);
if (v_isShared_861_ == 0)
{
lean_ctor_set(v___x_860_, 0, v___x_862_);
v___x_864_ = v___x_860_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_871_; 
v_reuseFailAlloc_871_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_871_, 0, v___x_862_);
lean_ctor_set_uint64(v_reuseFailAlloc_871_, sizeof(void*)*1, v_tid_857_);
v___x_864_ = v_reuseFailAlloc_871_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
lean_object* v___x_866_; 
if (v_isShared_856_ == 0)
{
lean_ctor_set(v___x_855_, 4, v___x_864_);
v___x_866_ = v___x_855_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_870_; 
v_reuseFailAlloc_870_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_870_, 0, v_env_845_);
lean_ctor_set(v_reuseFailAlloc_870_, 1, v_nextMacroScope_846_);
lean_ctor_set(v_reuseFailAlloc_870_, 2, v_ngen_847_);
lean_ctor_set(v_reuseFailAlloc_870_, 3, v_auxDeclNGen_848_);
lean_ctor_set(v_reuseFailAlloc_870_, 4, v___x_864_);
lean_ctor_set(v_reuseFailAlloc_870_, 5, v_cache_849_);
lean_ctor_set(v_reuseFailAlloc_870_, 6, v_recordedDeps_850_);
lean_ctor_set(v_reuseFailAlloc_870_, 7, v_messages_851_);
lean_ctor_set(v_reuseFailAlloc_870_, 8, v_infoState_852_);
lean_ctor_set(v_reuseFailAlloc_870_, 9, v_snapshotTasks_853_);
v___x_866_ = v_reuseFailAlloc_870_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
lean_object* v___x_867_; lean_object* v___y_868_; uint8_t v___y_869_; 
v___x_867_ = lean_st_ref_put(v___y_809_, v___x_866_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___redArg(v_fst_811_);
v___y_868_ = _res.v0;
v___y_869_ = _res.v1;
}
lean_dec(v_fst_811_);
struct lean_results_1 _res = {v___y_868_, v___y_869_};
return _res;
}
}
}
}
}
else
{
goto v___jp_836_;
}
}
else
{
goto v___jp_836_;
}
}
v___jp_874_:
{
double v___x_876_; double v___x_877_; double v___x_878_; uint8_t v___x_879_; 
v___x_876_ = lean_unbox_float(v_snd_822_);
v___x_877_ = lean_unbox_float(v_fst_821_);
v___x_878_ = lean_float_sub(v___x_876_, v___x_877_);
v___x_879_ = lean_float_decLt(v___y_875_, v___x_878_);
v___y_842_ = v___x_879_;
goto v___jp_841_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___boxed(lean_object** _args){
lean_object* v_cls_890_ = _args[0];
lean_object* v_collapsed_891_ = _args[1];
lean_object* v_tag_892_ = _args[2];
lean_object* v_opts_893_ = _args[3];
lean_object* v_clsEnabled_894_ = _args[4];
lean_object* v_oldTraces_895_ = _args[5];
lean_object* v_msg_896_ = _args[6];
lean_object* v_resStartStop_897_ = _args[7];
lean_object* v___y_898_ = _args[8];
lean_object* v___y_899_ = _args[9];
lean_object* v___y_900_ = _args[10];
lean_object* v___y_901_ = _args[11];
lean_object* v___y_902_ = _args[12];
lean_object* v___y_903_ = _args[13];
lean_object* v___y_904_ = _args[14];
lean_object* v___y_905_ = _args[15];
lean_object* v___y_906_ = _args[16];
lean_object* v___y_907_ = _args[17];
lean_object* v___y_908_ = _args[18];
lean_object* v___y_909_ = _args[19];
_start:
{
uint8_t v_collapsed_boxed_910_; uint8_t v_clsEnabled_boxed_911_; lean_object* v_res_912_; 
v_collapsed_boxed_910_ = lean_unbox(v_collapsed_891_);
v_clsEnabled_boxed_911_ = lean_unbox(v_clsEnabled_894_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5(v_cls_890_, v_collapsed_boxed_910_, v_tag_892_, v_opts_893_, v_clsEnabled_boxed_911_, v_oldTraces_895_, v_msg_896_, v_resStartStop_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_);
v_res_912_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_912_, 0, _res.v0);
}
lean_dec(v___y_908_);
lean_dec_ref(v___y_907_);
lean_dec(v___y_906_);
lean_dec_ref(v___y_905_);
lean_dec(v___y_904_);
lean_dec_ref(v___y_903_);
lean_dec(v___y_902_);
lean_dec_ref(v___y_901_);
lean_dec(v___y_900_);
lean_dec(v___y_899_);
lean_dec_ref(v___y_898_);
lean_dec_ref(v_opts_893_);
return v_res_912_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg(lean_object* v_cls_916_, lean_object* v_msg_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_){
_start:
{
lean_object* v_ref_923_; lean_object* v___y_924_; uint8_t v___y_925_; lean_object* v___x_926_; lean_object* v_traceState_927_; lean_object* v_env_928_; lean_object* v_nextMacroScope_929_; lean_object* v_ngen_930_; lean_object* v_auxDeclNGen_931_; lean_object* v_cache_932_; lean_object* v_recordedDeps_933_; lean_object* v_messages_934_; lean_object* v_infoState_935_; lean_object* v_snapshotTasks_936_; lean_object* v___x_938_; uint8_t v_isShared_939_; uint8_t v_isSharedCheck_964_; 
v_ref_923_ = lean_ctor_get(v___y_920_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1_spec__1(v_msg_917_, v___y_918_, v___y_919_, v___y_920_, v___y_921_);
v___y_924_ = _res.v0;
v___y_925_ = _res.v1;
}
v___x_926_ = lean_st_ref_take(v___y_921_);
v_traceState_927_ = lean_ctor_get(v___x_926_, 4);
v_env_928_ = lean_ctor_get(v___x_926_, 0);
v_nextMacroScope_929_ = lean_ctor_get(v___x_926_, 1);
v_ngen_930_ = lean_ctor_get(v___x_926_, 2);
v_auxDeclNGen_931_ = lean_ctor_get(v___x_926_, 3);
v_cache_932_ = lean_ctor_get(v___x_926_, 5);
v_recordedDeps_933_ = lean_ctor_get(v___x_926_, 6);
v_messages_934_ = lean_ctor_get(v___x_926_, 7);
v_infoState_935_ = lean_ctor_get(v___x_926_, 8);
v_snapshotTasks_936_ = lean_ctor_get(v___x_926_, 9);
v_isSharedCheck_964_ = !lean_is_exclusive(v___x_926_);
if (v_isSharedCheck_964_ == 0)
{
v___x_938_ = v___x_926_;
v_isShared_939_ = v_isSharedCheck_964_;
goto v_resetjp_937_;
}
else
{
lean_inc(v_snapshotTasks_936_);
lean_inc(v_infoState_935_);
lean_inc(v_messages_934_);
lean_inc(v_recordedDeps_933_);
lean_inc(v_cache_932_);
lean_inc(v_traceState_927_);
lean_inc(v_auxDeclNGen_931_);
lean_inc(v_ngen_930_);
lean_inc(v_nextMacroScope_929_);
lean_inc(v_env_928_);
lean_dec(v___x_926_);
v___x_938_ = lean_box(0);
v_isShared_939_ = v_isSharedCheck_964_;
goto v_resetjp_937_;
}
v_resetjp_937_:
{
uint64_t v_tid_940_; lean_object* v_traces_941_; lean_object* v___x_943_; uint8_t v_isShared_944_; uint8_t v_isSharedCheck_963_; 
v_tid_940_ = lean_ctor_get_uint64(v_traceState_927_, sizeof(void*)*1);
v_traces_941_ = lean_ctor_get(v_traceState_927_, 0);
v_isSharedCheck_963_ = !lean_is_exclusive(v_traceState_927_);
if (v_isSharedCheck_963_ == 0)
{
v___x_943_ = v_traceState_927_;
v_isShared_944_ = v_isSharedCheck_963_;
goto v_resetjp_942_;
}
else
{
lean_inc(v_traces_941_);
lean_dec(v_traceState_927_);
v___x_943_ = lean_box(0);
v_isShared_944_ = v_isSharedCheck_963_;
goto v_resetjp_942_;
}
v_resetjp_942_:
{
lean_object* v___x_945_; lean_object* v___x_946_; double v___x_947_; uint8_t v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_956_; 
v___x_945_ = lean_box(0);
v___x_946_ = lean_box(0);
v___x_947_ = lean_float_of_bits(0ULL);
v___x_948_ = 0;
v___x_949_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__0));
v___x_950_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_950_, 0, v_cls_916_);
lean_ctor_set(v___x_950_, 1, v___x_946_);
lean_ctor_set(v___x_950_, 2, v___x_949_);
lean_ctor_set_float(v___x_950_, sizeof(void*)*3, v___x_947_);
lean_ctor_set_float(v___x_950_, sizeof(void*)*3 + 8, v___x_947_);
lean_ctor_set_uint8(v___x_950_, sizeof(void*)*3 + 16, v___x_948_);
v___x_951_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__1));
v___x_952_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_952_, 0, v___x_950_);
lean_ctor_set(v___x_952_, 1, v___y_924_);
lean_ctor_set(v___x_952_, 2, v___x_951_);
lean_inc(v_ref_923_);
v___x_953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_953_, 0, v_ref_923_);
lean_ctor_set(v___x_953_, 1, v___x_952_);
v___x_954_ = l_Lean_PersistentArray_push___redArg(v_traces_941_, v___x_953_);
if (v_isShared_944_ == 0)
{
lean_ctor_set(v___x_943_, 0, v___x_954_);
v___x_956_ = v___x_943_;
goto v_reusejp_955_;
}
else
{
lean_object* v_reuseFailAlloc_962_; 
v_reuseFailAlloc_962_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_962_, 0, v___x_954_);
lean_ctor_set_uint64(v_reuseFailAlloc_962_, sizeof(void*)*1, v_tid_940_);
v___x_956_ = v_reuseFailAlloc_962_;
goto v_reusejp_955_;
}
v_reusejp_955_:
{
lean_object* v___x_958_; 
if (v_isShared_939_ == 0)
{
lean_ctor_set(v___x_938_, 4, v___x_956_);
v___x_958_ = v___x_938_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_961_; 
v_reuseFailAlloc_961_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_961_, 0, v_env_928_);
lean_ctor_set(v_reuseFailAlloc_961_, 1, v_nextMacroScope_929_);
lean_ctor_set(v_reuseFailAlloc_961_, 2, v_ngen_930_);
lean_ctor_set(v_reuseFailAlloc_961_, 3, v_auxDeclNGen_931_);
lean_ctor_set(v_reuseFailAlloc_961_, 4, v___x_956_);
lean_ctor_set(v_reuseFailAlloc_961_, 5, v_cache_932_);
lean_ctor_set(v_reuseFailAlloc_961_, 6, v_recordedDeps_933_);
lean_ctor_set(v_reuseFailAlloc_961_, 7, v_messages_934_);
lean_ctor_set(v_reuseFailAlloc_961_, 8, v_infoState_935_);
lean_ctor_set(v_reuseFailAlloc_961_, 9, v_snapshotTasks_936_);
v___x_958_ = v_reuseFailAlloc_961_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
lean_object* v___x_959_; uint8_t v_tag_960_; 
v___x_959_ = lean_st_ref_put(v___y_921_, v___x_958_);
v_tag_960_ = 0;
struct lean_results_1 _res = {v___x_945_, v_tag_960_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___boxed(lean_object* v_cls_965_, lean_object* v_msg_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_){
_start:
{
lean_object* v_res_972_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg(v_cls_965_, v_msg_966_, v___y_967_, v___y_968_, v___y_969_, v___y_970_);
v_res_972_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_972_, 0, _res.v0);
}
lean_dec(v___y_970_);
lean_dec_ref(v___y_969_);
lean_dec(v___y_968_);
lean_dec_ref(v___y_967_);
return v_res_972_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5(void){
_start:
{
lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; 
v___x_982_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2));
v___x_983_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__4));
v___x_984_ = l_Lean_Name_append(v___x_983_, v___x_982_);
return v___x_984_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__7(void){
_start:
{
lean_object* v___x_986_; lean_object* v___x_987_; 
v___x_986_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__6));
v___x_987_ = l_Lean_stringToMessageData(v___x_986_);
return v___x_987_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2(lean_object* v_as_988_, size_t v_sz_989_, size_t v_i_990_, lean_object* v_b_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_){
_start:
{
lean_object* v_a_1005_; uint8_t v___x_1010_; 
v___x_1010_ = lean_usize_dec_lt(v_i_990_, v_sz_989_);
if (v___x_1010_ == 0)
{
uint8_t v_tag_1011_; 
v_tag_1011_ = 0;
struct lean_results_1 _res = {v_b_991_, v_tag_1011_};
return _res;
}
else
{
lean_object* v_a_1012_; lean_object* v_toCold_1013_; lean_object* v_options_1014_; lean_object* v_fst_1015_; lean_object* v_snd_1016_; lean_object* v___x_1018_; uint8_t v_isShared_1019_; uint8_t v_isSharedCheck_1037_; 
v_a_1012_ = lean_array_uget(v_as_988_, v_i_990_);
v_toCold_1013_ = lean_ctor_get(v___y_1001_, 0);
v_options_1014_ = lean_ctor_get(v_toCold_1013_, 2);
v_fst_1015_ = lean_ctor_get(v_a_1012_, 0);
v_snd_1016_ = lean_ctor_get(v_a_1012_, 1);
v_isSharedCheck_1037_ = !lean_is_exclusive(v_a_1012_);
if (v_isSharedCheck_1037_ == 0)
{
v___x_1018_ = v_a_1012_;
v_isShared_1019_ = v_isSharedCheck_1037_;
goto v_resetjp_1017_;
}
else
{
lean_inc(v_snd_1016_);
lean_inc(v_fst_1015_);
lean_dec(v_a_1012_);
v___x_1018_ = lean_box(0);
v_isShared_1019_ = v_isSharedCheck_1037_;
goto v_resetjp_1017_;
}
v_resetjp_1017_:
{
lean_object* v_inheritedTraceOptions_1020_; uint8_t v_hasTrace_1021_; lean_object* v___x_1022_; 
v_inheritedTraceOptions_1020_ = lean_ctor_get(v_toCold_1013_, 11);
v_hasTrace_1021_ = lean_ctor_get_uint8(v_options_1014_, sizeof(void*)*1);
v___x_1022_ = lean_box(0);
if (v_hasTrace_1021_ == 0)
{
lean_del_object(v___x_1018_);
lean_dec(v_snd_1016_);
lean_dec(v_fst_1015_);
v_a_1005_ = v___x_1022_;
goto v___jp_1004_;
}
else
{
lean_object* v___x_1023_; lean_object* v___x_1024_; uint8_t v___x_1025_; 
v___x_1023_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2));
v___x_1024_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5);
v___x_1025_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1020_, v_options_1014_, v___x_1024_);
if (v___x_1025_ == 0)
{
lean_del_object(v___x_1018_);
lean_dec(v_snd_1016_);
lean_dec(v_fst_1015_);
v_a_1005_ = v___x_1022_;
goto v___jp_1004_;
}
else
{
lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1029_; 
v___x_1026_ = l_Lean_MessageData_ofName(v_fst_1015_);
v___x_1027_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__7);
if (v_isShared_1019_ == 0)
{
lean_ctor_set_tag(v___x_1018_, 8);
lean_ctor_set(v___x_1018_, 1, v___x_1027_);
lean_ctor_set(v___x_1018_, 0, v___x_1026_);
v___x_1029_ = v___x_1018_;
goto v_reusejp_1028_;
}
else
{
lean_object* v_reuseFailAlloc_1036_; 
v_reuseFailAlloc_1036_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1036_, 0, v___x_1026_);
lean_ctor_set(v_reuseFailAlloc_1036_, 1, v___x_1027_);
v___x_1029_ = v_reuseFailAlloc_1036_;
goto v_reusejp_1028_;
}
v_reusejp_1028_:
{
lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___y_1034_; uint8_t v___y_1035_; 
v___x_1030_ = l_Nat_reprFast(v_snd_1016_);
lean_dec(v_snd_1016_);
v___x_1031_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1031_, 0, v___x_1030_);
v___x_1032_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1032_, 0, v___x_1031_);
v___x_1033_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1033_, 0, v___x_1029_);
lean_ctor_set(v___x_1033_, 1, v___x_1032_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg(v___x_1023_, v___x_1033_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_);
v___y_1034_ = _res.v0;
v___y_1035_ = _res.v1;
}
if (v___y_1035_ == 0)
{
lean_dec(v___y_1034_);
v_a_1005_ = v___x_1022_;
goto v___jp_1004_;
}
else
{
struct lean_results_1 _res = {v___y_1034_, v___y_1035_};
return _res;
}
}
}
}
}
}
v___jp_1004_:
{
size_t v___x_1006_; size_t v___x_1007_; 
v___x_1006_ = ((size_t)1ULL);
v___x_1007_ = lean_usize_add(v_i_990_, v___x_1006_);
v_i_990_ = v___x_1007_;
v_b_991_ = v_a_1005_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___boxed(lean_object* v_as_1038_, lean_object* v_sz_1039_, lean_object* v_i_1040_, lean_object* v_b_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_){
_start:
{
size_t v_sz_boxed_1054_; size_t v_i_boxed_1055_; lean_object* v_res_1056_; 
v_sz_boxed_1054_ = lean_unbox_usize(v_sz_1039_);
lean_dec(v_sz_1039_);
v_i_boxed_1055_ = lean_unbox_usize(v_i_1040_);
lean_dec(v_i_1040_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2(v_as_1038_, v_sz_boxed_1054_, v_i_boxed_1055_, v_b_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_);
v_res_1056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1056_, 0, _res.v0);
}
lean_dec(v___y_1052_);
lean_dec_ref(v___y_1051_);
lean_dec(v___y_1050_);
lean_dec_ref(v___y_1049_);
lean_dec(v___y_1048_);
lean_dec_ref(v___y_1047_);
lean_dec(v___y_1046_);
lean_dec_ref(v___y_1045_);
lean_dec(v___y_1044_);
lean_dec(v___y_1043_);
lean_dec_ref(v___y_1042_);
lean_dec_ref(v_as_1038_);
return v_res_1056_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__7(lean_object* v_x_1057_, lean_object* v_x_1058_){
_start:
{
if (!lean_is_scalar(v_x_1058_))
{
lean_object* v_key_1059_; lean_object* v_value_1060_; lean_object* v_tail_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; 
v_key_1059_ = lean_ctor_get(v_x_1058_, 0);
v_value_1060_ = lean_ctor_get(v_x_1058_, 1);
v_tail_1061_ = lean_ctor_get(v_x_1058_, 2);
lean_inc(v_value_1060_);
lean_inc(v_key_1059_);
v___x_1062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1062_, 0, v_key_1059_);
lean_ctor_set(v___x_1062_, 1, v_value_1060_);
v___x_1063_ = lean_array_push(v_x_1057_, v___x_1062_);
v_x_1057_ = v___x_1063_;
v_x_1058_ = v_tail_1061_;
goto _start;
}
else
{
return v_x_1057_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__7___boxed(lean_object* v_x_1065_, lean_object* v_x_1066_){
_start:
{
lean_object* v_res_1067_; 
v_res_1067_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__7(v_x_1065_, v_x_1066_);
lean_dec(v_x_1066_);
return v_res_1067_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__8(lean_object* v_as_1068_, size_t v_i_1069_, size_t v_stop_1070_, lean_object* v_b_1071_){
_start:
{
uint8_t v___x_1072_; 
v___x_1072_ = lean_usize_dec_eq(v_i_1069_, v_stop_1070_);
if (v___x_1072_ == 0)
{
lean_object* v___x_1073_; lean_object* v___x_1074_; size_t v___x_1075_; size_t v___x_1076_; 
v___x_1073_ = lean_array_uget_borrowed(v_as_1068_, v_i_1069_);
v___x_1074_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__7(v_b_1071_, v___x_1073_);
v___x_1075_ = ((size_t)1ULL);
v___x_1076_ = lean_usize_add(v_i_1069_, v___x_1075_);
v_i_1069_ = v___x_1076_;
v_b_1071_ = v___x_1074_;
goto _start;
}
else
{
return v_b_1071_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__8___boxed(lean_object* v_as_1078_, lean_object* v_i_1079_, lean_object* v_stop_1080_, lean_object* v_b_1081_){
_start:
{
size_t v_i_boxed_1082_; size_t v_stop_boxed_1083_; lean_object* v_res_1084_; 
v_i_boxed_1082_ = lean_unbox_usize(v_i_1079_);
lean_dec(v_i_1079_);
v_stop_boxed_1083_ = lean_unbox_usize(v_stop_1080_);
lean_dec(v_stop_1080_);
v_res_1084_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__8(v_as_1078_, v_i_boxed_1082_, v_stop_boxed_1083_, v_b_1081_);
lean_dec_ref(v_as_1078_);
return v_res_1084_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg(lean_object* v_as_1085_, size_t v_lo_1086_, size_t v_hi_1087_, size_t v_i_1088_, size_t v_k_1089_){
_start:
{
uint8_t v___x_1090_; 
v___x_1090_ = lean_usize_dec_lt(v_k_1089_, v_hi_1087_);
if (v___x_1090_ == 0)
{
uint8_t v___x_1091_; 
v___x_1091_ = lean_usize_dec_eq(v_lo_1086_, v_hi_1087_);
if (v___x_1091_ == 0)
{
lean_object* v_as_1092_; uint8_t v___x_1093_; 
v_as_1092_ = lean_array_uswap(v_as_1085_, v_i_1088_, v_hi_1087_);
v___x_1093_ = lean_usize_dec_le(v_hi_1087_, v_i_1088_);
if (v___x_1093_ == 0)
{
lean_object* v___x_1094_; size_t v___x_1095_; size_t v___x_1096_; 
v___x_1094_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg(v_as_1092_, v_lo_1086_, v_i_1088_, v_lo_1086_, v_lo_1086_);
v___x_1095_ = ((size_t)1ULL);
v___x_1096_ = lean_usize_add(v_i_1088_, v___x_1095_);
v_as_1085_ = v___x_1094_;
v_lo_1086_ = v___x_1096_;
v_i_1088_ = v___x_1096_;
v_k_1089_ = v___x_1096_;
goto _start;
}
else
{
return v_as_1092_;
}
}
else
{
return v_as_1085_;
}
}
else
{
lean_object* v___y_1099_; uint8_t v___x_1111_; 
v___x_1111_ = lean_usize_dec_eq(v_k_1089_, v_lo_1086_);
if (v___x_1111_ == 0)
{
v___y_1099_ = v_as_1085_;
goto v___jp_1098_;
}
else
{
size_t v___x_1112_; size_t v___x_1113_; size_t v___x_1114_; size_t v_mid_1115_; lean_object* v___y_1117_; lean_object* v___y_1123_; lean_object* v___x_1128_; lean_object* v___x_1129_; uint8_t v___x_1130_; 
v___x_1112_ = lean_usize_sub(v_hi_1087_, v_lo_1086_);
v___x_1113_ = ((size_t)1ULL);
v___x_1114_ = lean_usize_shift_right(v___x_1112_, v___x_1113_);
v_mid_1115_ = lean_usize_add(v_lo_1086_, v___x_1114_);
v___x_1128_ = lean_array_uget_borrowed(v_as_1085_, v_mid_1115_);
v___x_1129_ = lean_array_uget_borrowed(v_as_1085_, v_lo_1086_);
v___x_1130_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1(v___x_1128_, v___x_1129_);
if (v___x_1130_ == 0)
{
v___y_1123_ = v_as_1085_;
goto v___jp_1122_;
}
else
{
lean_object* v___x_1131_; 
v___x_1131_ = lean_array_uswap(v_as_1085_, v_lo_1086_, v_mid_1115_);
v___y_1123_ = v___x_1131_;
goto v___jp_1122_;
}
v___jp_1116_:
{
lean_object* v___x_1118_; lean_object* v___x_1119_; uint8_t v___x_1120_; 
v___x_1118_ = lean_array_uget_borrowed(v___y_1117_, v_mid_1115_);
v___x_1119_ = lean_array_uget_borrowed(v___y_1117_, v_hi_1087_);
v___x_1120_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1(v___x_1118_, v___x_1119_);
if (v___x_1120_ == 0)
{
v___y_1099_ = v___y_1117_;
goto v___jp_1098_;
}
else
{
lean_object* v___x_1121_; 
v___x_1121_ = lean_array_uswap(v___y_1117_, v_mid_1115_, v_hi_1087_);
v___y_1099_ = v___x_1121_;
goto v___jp_1098_;
}
}
v___jp_1122_:
{
lean_object* v___x_1124_; lean_object* v___x_1125_; uint8_t v___x_1126_; 
v___x_1124_ = lean_array_uget_borrowed(v___y_1123_, v_hi_1087_);
v___x_1125_ = lean_array_uget_borrowed(v___y_1123_, v_lo_1086_);
v___x_1126_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1(v___x_1124_, v___x_1125_);
if (v___x_1126_ == 0)
{
v___y_1117_ = v___y_1123_;
goto v___jp_1116_;
}
else
{
lean_object* v___x_1127_; 
v___x_1127_ = lean_array_uswap(v___y_1123_, v_lo_1086_, v_hi_1087_);
v___y_1117_ = v___x_1127_;
goto v___jp_1116_;
}
}
}
v___jp_1098_:
{
lean_object* v___x_1100_; lean_object* v___x_1101_; uint8_t v___x_1102_; 
v___x_1100_ = lean_array_uget_borrowed(v___y_1099_, v_k_1089_);
v___x_1101_ = lean_array_uget_borrowed(v___y_1099_, v_hi_1087_);
v___x_1102_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1(v___x_1100_, v___x_1101_);
if (v___x_1102_ == 0)
{
size_t v___x_1103_; size_t v___x_1104_; 
v___x_1103_ = ((size_t)1ULL);
v___x_1104_ = lean_usize_add(v_k_1089_, v___x_1103_);
v_as_1085_ = v___y_1099_;
v_k_1089_ = v___x_1104_;
goto _start;
}
else
{
lean_object* v___x_1106_; size_t v___x_1107_; size_t v___x_1108_; size_t v___x_1109_; 
v___x_1106_ = lean_array_uswap(v___y_1099_, v_i_1088_, v_k_1089_);
v___x_1107_ = ((size_t)1ULL);
v___x_1108_ = lean_usize_add(v_i_1088_, v___x_1107_);
v___x_1109_ = lean_usize_add(v_k_1089_, v___x_1107_);
v_as_1085_ = v___x_1106_;
v_i_1088_ = v___x_1108_;
v_k_1089_ = v___x_1109_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg___boxed(lean_object* v_as_1132_, lean_object* v_lo_1133_, lean_object* v_hi_1134_, lean_object* v_i_1135_, lean_object* v_k_1136_){
_start:
{
size_t v_lo_boxed_1137_; size_t v_hi_boxed_1138_; size_t v_i_boxed_1139_; size_t v_k_boxed_1140_; lean_object* v_res_1141_; 
v_lo_boxed_1137_ = lean_unbox_usize(v_lo_1133_);
lean_dec(v_lo_1133_);
v_hi_boxed_1138_ = lean_unbox_usize(v_hi_1134_);
lean_dec(v_hi_1134_);
v_i_boxed_1139_ = lean_unbox_usize(v_i_1135_);
lean_dec(v_i_1135_);
v_k_boxed_1140_ = lean_unbox_usize(v_k_1136_);
lean_dec(v_k_1136_);
v_res_1141_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg(v_as_1132_, v_lo_boxed_1137_, v_hi_boxed_1138_, v_i_boxed_1139_, v_k_boxed_1140_);
return v_res_1141_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__10(void){
_start:
{
lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; 
v___x_1161_ = lean_box(0);
v___x_1162_ = lean_unsigned_to_nat(16u);
v___x_1163_ = lean_mk_array(v___x_1162_, v___x_1161_);
return v___x_1163_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__11(void){
_start:
{
lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; 
v___x_1164_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__10, &l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__10);
v___x_1165_ = lean_unsigned_to_nat(0u);
v___x_1166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1166_, 0, v___x_1165_);
lean_ctor_set(v___x_1166_, 1, v___x_1164_);
return v___x_1166_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__12(void){
_start:
{
lean_object* v___x_1167_; lean_object* v___x_1168_; 
v___x_1167_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__11, &l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__11_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__11);
v___x_1168_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1167_);
lean_ctor_set(v___x_1168_, 1, v___x_1167_);
lean_ctor_set(v___x_1168_, 2, v___x_1167_);
lean_ctor_set(v___x_1168_, 3, v___x_1167_);
return v___x_1168_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(lean_object* v_k_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_){
_start:
{
lean_object* v___f_1193_; lean_object* v___f_1194_; lean_object* v___x_1195_; lean_object* v___y_1196_; uint8_t v___y_1197_; 
v___f_1193_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__0));
v___f_1194_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__1));
v___x_1195_ = l_Lean_Meta_Tactic_BVDecide_bvNormalizeExt;
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_SymSimpExtension_getTheorems___redArg(v___x_1195_, v_a_1191_);
v___y_1196_ = _res.v0;
v___y_1197_ = _res.v1;
}
if (v___y_1197_ == 0)
{
lean_object* v_config_1198_; lean_object* v_maxSteps_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; uint8_t v___x_1202_; lean_object* v___f_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___f_1209_; lean_object* v___f_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v_target_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___y_1218_; uint8_t v___y_1219_; 
v_config_1198_ = lean_ctor_get(v_a_1181_, 0);
v_maxSteps_1199_ = lean_ctor_get(v_config_1198_, 1);
v___x_1200_ = lean_unsigned_to_nat(2u);
lean_inc_n(v_maxSteps_1199_, 2);
v___x_1201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1201_, 0, v_maxSteps_1199_);
lean_ctor_set(v___x_1201_, 1, v___x_1200_);
v___x_1202_ = 1;
v___f_1203_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__6));
v___x_1204_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__7));
v___x_1205_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__9));
v___x_1206_ = lean_unsigned_to_nat(0u);
v___x_1207_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__12, &l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__12_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__12);
v___x_1208_ = lean_st_mk_ref(v___x_1207_);
lean_inc(v___x_1208_);
v___f_1209_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__7___boxed), 15, 3);
lean_closure_set(v___f_1209_, 0, v___x_1208_);
lean_closure_set(v___f_1209_, 1, v___y_1196_);
lean_closure_set(v___f_1209_, 2, v___x_1205_);
v___f_1210_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__8___boxed), 13, 2);
lean_closure_set(v___f_1210_, 0, v___x_1204_);
lean_closure_set(v___f_1210_, 1, v___f_1209_);
v___x_1211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1211_, 0, v___f_1203_);
lean_ctor_set(v___x_1211_, 1, v___f_1210_);
v___x_1212_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1212_, 0, v_maxSteps_1199_);
lean_ctor_set_uint8(v___x_1212_, sizeof(void*)*1, v___x_1202_);
v___x_1213_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__15));
v___x_1214_ = lean_st_ref_get(v_a_1182_);
v_target_1215_ = lean_ctor_get(v___x_1214_, 2);
lean_inc_ref(v_target_1215_);
lean_dec(v___x_1214_);
v___x_1216_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(v_target_1215_);
lean_dec_ref(v_target_1215_);
v___x_1217_ = lean_apply_4(v_k_1180_, v___x_1213_, v___x_1212_, v___x_1211_, v___x_1201_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg(v___x_1216_, v___x_1217_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1218_ = _res.v0;
v___y_1219_ = _res.v1;
}
if (v___y_1219_ == 0)
{
lean_object* v___y_1221_; lean_object* v_toCold_1225_; lean_object* v_options_1226_; uint8_t v_hasTrace_1227_; 
v_toCold_1225_ = lean_ctor_get(v_a_1190_, 0);
v_options_1226_ = lean_ctor_get(v_toCold_1225_, 2);
v_hasTrace_1227_ = lean_ctor_get_uint8(v_options_1226_, sizeof(void*)*1);
if (v_hasTrace_1227_ == 0)
{
lean_dec(v___x_1208_);
struct lean_results_1 _res = {v___y_1218_, v___y_1219_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; uint8_t v___x_1231_; lean_object* v___y_1233_; lean_object* v___y_1234_; lean_object* v___y_1235_; lean_object* v_a_1236_; lean_object* v___y_1249_; lean_object* v___y_1250_; lean_object* v___y_1251_; lean_object* v_a_1252_; 
v_inheritedTraceOptions_1228_ = lean_ctor_get(v_toCold_1225_, 11);
v___x_1229_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2));
v___x_1230_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5);
v___x_1231_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1228_, v_options_1226_, v___x_1230_);
if (v___x_1231_ == 0)
{
lean_dec(v___x_1208_);
struct lean_results_1 _res = {v___y_1218_, v___y_1219_};
return _res;
}
else
{
lean_object* v___x_1261_; lean_object* v___y_1263_; lean_object* v___y_1283_; lean_object* v___y_1284_; lean_object* v___y_1285_; lean_object* v___y_1286_; lean_object* v___y_1295_; lean_object* v___y_1296_; lean_object* v___y_1297_; lean_object* v___y_1298_; lean_object* v___y_1301_; lean_object* v_statistics_1307_; lean_object* v_size_1308_; lean_object* v_buckets_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; uint8_t v___x_1312_; 
v___x_1261_ = lean_st_ref_get(v___x_1208_);
lean_dec(v___x_1208_);
v_statistics_1307_ = lean_ctor_get(v___x_1261_, 3);
lean_inc_ref(v_statistics_1307_);
lean_dec(v___x_1261_);
v_size_1308_ = lean_ctor_get(v_statistics_1307_, 0);
lean_inc(v_size_1308_);
v_buckets_1309_ = lean_ctor_get(v_statistics_1307_, 1);
lean_inc_ref(v_buckets_1309_);
lean_dec_ref(v_statistics_1307_);
v___x_1310_ = lean_mk_empty_array_with_capacity(v_size_1308_);
lean_dec(v_size_1308_);
v___x_1311_ = lean_array_get_size(v_buckets_1309_);
v___x_1312_ = lean_nat_dec_lt(v___x_1206_, v___x_1311_);
if (v___x_1312_ == 0)
{
lean_dec_ref(v_buckets_1309_);
v___y_1301_ = v___x_1310_;
goto v___jp_1300_;
}
else
{
size_t v___x_1313_; size_t v___x_1314_; lean_object* v___x_1315_; 
v___x_1313_ = ((size_t)0ULL);
v___x_1314_ = lean_usize_of_nat(v___x_1311_);
v___x_1315_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__8(v_buckets_1309_, v___x_1313_, v___x_1314_, v___x_1310_);
lean_dec_ref(v_buckets_1309_);
v___y_1301_ = v___x_1315_;
goto v___jp_1300_;
}
v___jp_1262_:
{
lean_object* v___x_1264_; size_t v_sz_1265_; size_t v___x_1266_; lean_object* v___x_1267_; lean_object* v___y_1268_; uint8_t v___y_1269_; lean_object* v___x_1270_; uint8_t v___x_1271_; 
v___x_1264_ = lean_box(0);
v_sz_1265_ = lean_array_size(v___y_1263_);
v___x_1266_ = ((size_t)0ULL);
v___x_1267_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg(v_a_1191_);
v___y_1268_ = _res.v0;
v___y_1269_ = _res.v1;
}
v___x_1270_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1271_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__4(v_options_1226_, v___x_1270_);
if (v___x_1271_ == 0)
{
lean_object* v___x_1272_; lean_object* v___y_1273_; uint8_t v___y_1274_; 
v___x_1272_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2(v___y_1263_, v_sz_1265_, v___x_1266_, v___x_1264_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1273_ = _res.v0;
v___y_1274_ = _res.v1;
}
lean_dec_ref(v___y_1263_);
if (v___y_1274_ == 0)
{
lean_object* v___x_1275_; 
lean_dec(v___y_1273_);
v___x_1275_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__16));
v___y_1233_ = v___x_1272_;
v___y_1234_ = v___y_1268_;
v___y_1235_ = v___x_1267_;
v_a_1236_ = v___x_1275_;
goto v___jp_1232_;
}
else
{
lean_object* v___x_1276_; 
v___x_1276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1276_, 0, v___y_1273_);
v___y_1233_ = v___x_1272_;
v___y_1234_ = v___y_1268_;
v___y_1235_ = v___x_1267_;
v_a_1236_ = v___x_1276_;
goto v___jp_1232_;
}
}
else
{
lean_object* v___x_1277_; lean_object* v___y_1278_; uint8_t v___y_1279_; 
v___x_1277_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2(v___y_1263_, v_sz_1265_, v___x_1266_, v___x_1264_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___y_1278_ = _res.v0;
v___y_1279_ = _res.v1;
}
lean_dec_ref(v___y_1263_);
if (v___y_1279_ == 0)
{
lean_object* v___x_1280_; 
lean_dec(v___y_1278_);
v___x_1280_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__16));
v___y_1249_ = v___y_1268_;
v___y_1250_ = v___x_1277_;
v___y_1251_ = v___x_1267_;
v_a_1252_ = v___x_1280_;
goto v___jp_1248_;
}
else
{
lean_object* v___x_1281_; 
v___x_1281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1281_, 0, v___y_1278_);
v___y_1249_ = v___y_1268_;
v___y_1250_ = v___x_1277_;
v___y_1251_ = v___x_1267_;
v_a_1252_ = v___x_1281_;
goto v___jp_1248_;
}
}
}
v___jp_1282_:
{
size_t v___x_1287_; lean_object* v___x_1288_; uint8_t v___x_1289_; 
v___x_1287_ = lean_usize_of_nat(v___y_1285_);
v___x_1288_ = lean_usize_to_nat(v___x_1287_);
v___x_1289_ = lean_nat_dec_eq(v___x_1288_, v___y_1285_);
lean_dec(v___x_1288_);
if (v___x_1289_ == 0)
{
lean_object* v___x_1290_; 
v___x_1290_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1194_, v___y_1285_, v___y_1283_, v___y_1284_, v___y_1286_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1286_);
lean_dec(v___y_1285_);
v___y_1263_ = v___x_1290_;
goto v___jp_1262_;
}
else
{
size_t v_lo_1291_; size_t v_hi_1292_; lean_object* v___x_1293_; 
lean_dec(v___y_1285_);
v_lo_1291_ = lean_usize_of_nat(v___y_1284_);
lean_dec(v___y_1284_);
v_hi_1292_ = lean_usize_of_nat(v___y_1286_);
lean_dec(v___y_1286_);
v___x_1293_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg(v___y_1283_, v_lo_1291_, v_hi_1292_, v_lo_1291_, v_lo_1291_);
v___y_1263_ = v___x_1293_;
goto v___jp_1262_;
}
}
v___jp_1294_:
{
uint8_t v___x_1299_; 
v___x_1299_ = lean_nat_dec_le(v___y_1298_, v___y_1295_);
if (v___x_1299_ == 0)
{
lean_dec(v___y_1295_);
lean_inc(v___y_1298_);
v___y_1283_ = v___y_1296_;
v___y_1284_ = v___y_1298_;
v___y_1285_ = v___y_1297_;
v___y_1286_ = v___y_1298_;
goto v___jp_1282_;
}
else
{
v___y_1283_ = v___y_1296_;
v___y_1284_ = v___y_1298_;
v___y_1285_ = v___y_1297_;
v___y_1286_ = v___y_1295_;
goto v___jp_1282_;
}
}
v___jp_1300_:
{
lean_object* v___x_1302_; uint8_t v___x_1303_; 
v___x_1302_ = lean_array_get_size(v___y_1301_);
v___x_1303_ = lean_nat_dec_eq(v___x_1302_, v___x_1206_);
if (v___x_1303_ == 0)
{
lean_object* v___x_1304_; lean_object* v___x_1305_; uint8_t v___x_1306_; 
v___x_1304_ = lean_unsigned_to_nat(1u);
v___x_1305_ = lean_nat_sub(v___x_1302_, v___x_1304_);
v___x_1306_ = lean_nat_dec_le(v___x_1206_, v___x_1305_);
if (v___x_1306_ == 0)
{
lean_inc(v___x_1305_);
v___y_1295_ = v___x_1305_;
v___y_1296_ = v___y_1301_;
v___y_1297_ = v___x_1302_;
v___y_1298_ = v___x_1305_;
goto v___jp_1294_;
}
else
{
v___y_1295_ = v___x_1305_;
v___y_1296_ = v___y_1301_;
v___y_1297_ = v___x_1302_;
v___y_1298_ = v___x_1206_;
goto v___jp_1294_;
}
}
else
{
v___y_1263_ = v___y_1301_;
goto v___jp_1262_;
}
}
}
v___jp_1232_:
{
lean_object* v___x_1237_; double v___x_1238_; double v___x_1239_; double v___x_1240_; double v___x_1241_; double v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; 
v___x_1237_ = lean_io_mono_nanos_now();
v___x_1238_ = lean_float_of_nat(v___y_1233_);
lean_dec(v___y_1233_);
v___x_1239_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1240_ = lean_float_div(v___x_1238_, v___x_1239_);
v___x_1241_ = lean_float_of_nat(v___x_1237_);
lean_dec(v___x_1237_);
v___x_1242_ = lean_float_div(v___x_1241_, v___x_1239_);
v___x_1243_ = lean_box_float(v___x_1240_);
v___x_1244_ = lean_box_float(v___x_1242_);
v___x_1245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1245_, 0, v___x_1243_);
lean_ctor_set(v___x_1245_, 1, v___x_1244_);
v___x_1246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1246_, 0, v_a_1236_);
lean_ctor_set(v___x_1246_, 1, v___x_1245_);
lean_inc_ref(v___y_1235_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5(v___x_1229_, v___x_1202_, v___y_1235_, v_options_1226_, v___x_1231_, v___y_1234_, v___f_1193_, v___x_1246_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___x_1247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1247_, 0, _res.v0);
}
v___y_1221_ = v___x_1247_;
goto v___jp_1220_;
}
v___jp_1248_:
{
lean_object* v___x_1253_; double v___x_1254_; double v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; 
v___x_1253_ = lean_io_get_num_heartbeats();
v___x_1254_ = lean_float_of_nat(v___y_1250_);
lean_dec(v___y_1250_);
v___x_1255_ = lean_float_of_nat(v___x_1253_);
lean_dec(v___x_1253_);
v___x_1256_ = lean_box_float(v___x_1254_);
v___x_1257_ = lean_box_float(v___x_1255_);
v___x_1258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1258_, 0, v___x_1256_);
lean_ctor_set(v___x_1258_, 1, v___x_1257_);
v___x_1259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1259_, 0, v_a_1252_);
lean_ctor_set(v___x_1259_, 1, v___x_1258_);
lean_inc_ref(v___y_1251_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5(v___x_1229_, v___x_1202_, v___y_1251_, v_options_1226_, v___x_1231_, v___y_1249_, v___f_1193_, v___x_1259_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_);
v___x_1260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1260_, 0, _res.v0);
}
v___y_1221_ = v___x_1260_;
goto v___jp_1220_;
}
}
v___jp_1220_:
{
if (lean_ptr_tag(v___y_1221_) == 0)
{
uint8_t v_tag_1222_; 
lean_dec_ref_known(v___y_1221_, 1);
v_tag_1222_ = 0;
struct lean_results_1 _res = {v___y_1218_, v_tag_1222_};
return _res;
}
else
{
lean_object* v_a_1223_; uint8_t v_tag_1224_; 
lean_dec(v___y_1218_);
v_a_1223_ = lean_ctor_get(v___y_1221_, 0);
lean_inc(v_a_1223_);
lean_dec_ref_known(v___y_1221_, 1);
v_tag_1224_ = 1;
struct lean_results_1 _res = {v_a_1223_, v_tag_1224_};
return _res;
}
}
}
else
{
lean_dec(v___x_1208_);
struct lean_results_1 _res = {v___y_1218_, v___y_1219_};
return _res;
}
}
else
{
uint8_t v_tag_1316_; 
lean_dec_ref(v_k_1180_);
v_tag_1316_ = 1;
struct lean_results_1 _res = {v___y_1196_, v_tag_1316_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___boxed(lean_object* v_k_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_){
_start:
{
lean_object* v_res_1330_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v_k_1317_, v_a_1318_, v_a_1319_, v_a_1320_, v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_, v_a_1325_, v_a_1326_, v_a_1327_, v_a_1328_);
v_res_1330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1330_, 0, _res.v0);
}
lean_dec(v_a_1328_);
lean_dec_ref(v_a_1327_);
lean_dec(v_a_1326_);
lean_dec_ref(v_a_1325_);
lean_dec(v_a_1324_);
lean_dec_ref(v_a_1323_);
lean_dec(v_a_1322_);
lean_dec_ref(v_a_1321_);
lean_dec(v_a_1320_);
lean_dec(v_a_1319_);
lean_dec_ref(v_a_1318_);
return v_res_1330_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules(lean_object* v_00_u03b1_1331_, lean_object* v_k_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v_k_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___boxed(lean_object* v_00_u03b1_1347_, lean_object* v_k_1348_, lean_object* v_a_1349_, lean_object* v_a_1350_, lean_object* v_a_1351_, lean_object* v_a_1352_, lean_object* v_a_1353_, lean_object* v_a_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_){
_start:
{
lean_object* v_res_1361_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules(v_00_u03b1_1347_, v_k_1348_, v_a_1349_, v_a_1350_, v_a_1351_, v_a_1352_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_, v_a_1359_);
v_res_1361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1361_, 0, _res.v0);
}
lean_dec(v_a_1359_);
lean_dec_ref(v_a_1358_);
lean_dec(v_a_1357_);
lean_dec_ref(v_a_1356_);
lean_dec(v_a_1355_);
lean_dec_ref(v_a_1354_);
lean_dec(v_a_1353_);
lean_dec_ref(v_a_1352_);
lean_dec(v_a_1351_);
lean_dec(v_a_1350_);
lean_dec_ref(v_a_1349_);
return v_res_1361_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1(lean_object* v_cls_1362_, lean_object* v_msg_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg(v_cls_1362_, v_msg_1363_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___boxed(lean_object* v_cls_1378_, lean_object* v_msg_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_){
_start:
{
lean_object* v_res_1392_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1(v_cls_1378_, v_msg_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_);
v_res_1392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1392_, 0, _res.v0);
}
lean_dec(v___y_1390_);
lean_dec_ref(v___y_1389_);
lean_dec(v___y_1388_);
lean_dec_ref(v___y_1387_);
lean_dec(v___y_1386_);
lean_dec_ref(v___y_1385_);
lean_dec(v___y_1384_);
lean_dec_ref(v___y_1383_);
lean_dec(v___y_1382_);
lean_dec(v___y_1381_);
lean_dec_ref(v___y_1380_);
return v_res_1392_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7(lean_object* v_00_u03b1_1393_, lean_object* v_x_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___redArg(v_x_1394_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___boxed(lean_object* v_00_u03b1_1409_, lean_object* v_x_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_){
_start:
{
lean_object* v_res_1423_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7(v_00_u03b1_1409_, v_x_1410_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_);
v_res_1423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1423_, 0, _res.v0);
}
lean_dec(v___y_1421_);
lean_dec_ref(v___y_1420_);
lean_dec(v___y_1419_);
lean_dec_ref(v___y_1418_);
lean_dec(v___y_1417_);
lean_dec_ref(v___y_1416_);
lean_dec(v___y_1415_);
lean_dec_ref(v___y_1414_);
lean_dec(v___y_1413_);
lean_dec(v___y_1412_);
lean_dec_ref(v___y_1411_);
lean_dec_ref(v_x_1410_);
return v_res_1423_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6(lean_object* v_n_1424_, lean_object* v_as_1425_, size_t v_lo_1426_, size_t v_hi_1427_, size_t v_i_1428_, size_t v_k_1429_, lean_object* v_hli_1430_, lean_object* v_hik_1431_, lean_object* v_hkh_1432_, lean_object* v_hhn_1433_){
_start:
{
lean_object* v___x_1434_; 
v___x_1434_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg(v_as_1425_, v_lo_1426_, v_hi_1427_, v_i_1428_, v_k_1429_);
return v___x_1434_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___boxed(lean_object* v_n_1435_, lean_object* v_as_1436_, lean_object* v_lo_1437_, lean_object* v_hi_1438_, lean_object* v_i_1439_, lean_object* v_k_1440_, lean_object* v_hli_1441_, lean_object* v_hik_1442_, lean_object* v_hkh_1443_, lean_object* v_hhn_1444_){
_start:
{
size_t v_lo_boxed_1445_; size_t v_hi_boxed_1446_; size_t v_i_boxed_1447_; size_t v_k_boxed_1448_; lean_object* v_res_1449_; 
v_lo_boxed_1445_ = lean_unbox_usize(v_lo_1437_);
lean_dec(v_lo_1437_);
v_hi_boxed_1446_ = lean_unbox_usize(v_hi_1438_);
lean_dec(v_hi_1438_);
v_i_boxed_1447_ = lean_unbox_usize(v_i_1439_);
lean_dec(v_i_1439_);
v_k_boxed_1448_ = lean_unbox_usize(v_k_1440_);
lean_dec(v_k_1440_);
v_res_1449_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6(v_n_1435_, v_as_1436_, v_lo_boxed_1445_, v_hi_boxed_1446_, v_i_boxed_1447_, v_k_boxed_1448_, v_hli_1441_, v_hik_1442_, v_hkh_1443_, v_hhn_1444_);
lean_dec(v_n_1435_);
return v_res_1449_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6(lean_object* v_oldTraces_1450_, lean_object* v_data_1451_, lean_object* v_ref_1452_, lean_object* v_msg_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___redArg(v_oldTraces_1450_, v_data_1451_, v_ref_1452_, v_msg_1453_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___boxed(lean_object* v_oldTraces_1468_, lean_object* v_data_1469_, lean_object* v_ref_1470_, lean_object* v_msg_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_){
_start:
{
lean_object* v_res_1484_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6(v_oldTraces_1468_, v_data_1469_, v_ref_1470_, v_msg_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_);
v_res_1484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1484_, 0, _res.v0);
}
lean_dec(v___y_1482_);
lean_dec_ref(v___y_1481_);
lean_dec(v___y_1480_);
lean_dec_ref(v___y_1479_);
lean_dec(v___y_1478_);
lean_dec_ref(v___y_1477_);
lean_dec(v___y_1476_);
lean_dec_ref(v___y_1475_);
lean_dec(v___y_1474_);
lean_dec(v___y_1473_);
lean_dec_ref(v___y_1472_);
return v_res_1484_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__0(lean_object* v_snd_1485_, lean_object* v_a_1486_, lean_object* v___x_1487_, lean_object* v_____r_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_){
_start:
{
lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; uint8_t v_tag_1504_; 
v___x_1501_ = lean_array_push(v_snd_1485_, v_a_1486_);
v___x_1502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1502_, 0, v___x_1487_);
lean_ctor_set(v___x_1502_, 1, v___x_1501_);
v___x_1503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1503_, 0, v___x_1502_);
v_tag_1504_ = 0;
struct lean_results_1 _res = {v___x_1503_, v_tag_1504_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__0___boxed(lean_object* v_snd_1505_, lean_object* v_a_1506_, lean_object* v___x_1507_, lean_object* v_____r_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_){
_start:
{
lean_object* v_res_1521_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__0(v_snd_1505_, v_a_1506_, v___x_1507_, v_____r_1508_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_);
v_res_1521_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1521_, 0, _res.v0);
}
lean_dec(v___y_1519_);
lean_dec_ref(v___y_1518_);
lean_dec(v___y_1517_);
lean_dec_ref(v___y_1516_);
lean_dec(v___y_1515_);
lean_dec_ref(v___y_1514_);
lean_dec(v___y_1513_);
lean_dec_ref(v___y_1512_);
lean_dec(v___y_1511_);
lean_dec(v___y_1510_);
lean_dec_ref(v___y_1509_);
return v_res_1521_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__1(uint8_t v___x_1522_, lean_object* v___f_1523_, lean_object* v_____r_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_){
_start:
{
lean_object* v___x_1537_; lean_object* v_caches_1538_; lean_object* v_typeAnalysis_1539_; lean_object* v_target_1540_; lean_object* v_hypotheses_1541_; lean_object* v_eprBvProblem_1542_; lean_object* v___x_1544_; uint8_t v_isShared_1545_; uint8_t v_isSharedCheck_1552_; 
v___x_1537_ = lean_st_ref_take(v___y_1526_);
v_caches_1538_ = lean_ctor_get(v___x_1537_, 0);
v_typeAnalysis_1539_ = lean_ctor_get(v___x_1537_, 1);
v_target_1540_ = lean_ctor_get(v___x_1537_, 2);
v_hypotheses_1541_ = lean_ctor_get(v___x_1537_, 3);
v_eprBvProblem_1542_ = lean_ctor_get(v___x_1537_, 4);
v_isSharedCheck_1552_ = !lean_is_exclusive(v___x_1537_);
if (v_isSharedCheck_1552_ == 0)
{
v___x_1544_ = v___x_1537_;
v_isShared_1545_ = v_isSharedCheck_1552_;
goto v_resetjp_1543_;
}
else
{
lean_inc(v_eprBvProblem_1542_);
lean_inc(v_hypotheses_1541_);
lean_inc(v_target_1540_);
lean_inc(v_typeAnalysis_1539_);
lean_inc(v_caches_1538_);
lean_dec(v___x_1537_);
v___x_1544_ = lean_box(0);
v_isShared_1545_ = v_isSharedCheck_1552_;
goto v_resetjp_1543_;
}
v_resetjp_1543_:
{
lean_object* v___x_1546_; lean_object* v___x_1548_; 
v___x_1546_ = lean_box(0);
if (v_isShared_1545_ == 0)
{
v___x_1548_ = v___x_1544_;
goto v_reusejp_1547_;
}
else
{
lean_object* v_reuseFailAlloc_1551_; 
v_reuseFailAlloc_1551_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1551_, 0, v_caches_1538_);
lean_ctor_set(v_reuseFailAlloc_1551_, 1, v_typeAnalysis_1539_);
lean_ctor_set(v_reuseFailAlloc_1551_, 2, v_target_1540_);
lean_ctor_set(v_reuseFailAlloc_1551_, 3, v_hypotheses_1541_);
lean_ctor_set(v_reuseFailAlloc_1551_, 4, v_eprBvProblem_1542_);
v___x_1548_ = v_reuseFailAlloc_1551_;
goto v_reusejp_1547_;
}
v_reusejp_1547_:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; 
lean_ctor_set_uint8(v___x_1548_, sizeof(void*)*5, v___x_1522_);
v___x_1549_ = lean_st_ref_put(v___y_1526_, v___x_1548_);
lean_inc(v___y_1535_);
lean_inc_ref(v___y_1534_);
lean_inc(v___y_1533_);
lean_inc_ref(v___y_1532_);
lean_inc(v___y_1531_);
lean_inc_ref(v___y_1530_);
lean_inc(v___y_1529_);
lean_inc_ref(v___y_1528_);
lean_inc(v___y_1527_);
lean_inc(v___y_1526_);
lean_inc_ref(v___y_1525_);
v___x_1550_ = lean_apply_13(v___f_1523_, v___x_1546_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1550_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1550_);
lean_dec_ref(v___x_1550_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__1___boxed(lean_object* v___x_1553_, lean_object* v___f_1554_, lean_object* v_____r_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_){
_start:
{
uint8_t v___x_19793__boxed_1568_; lean_object* v_res_1569_; 
v___x_19793__boxed_1568_ = lean_unbox(v___x_1553_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__1(v___x_19793__boxed_1568_, v___f_1554_, v_____r_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_, v___y_1566_);
v_res_1569_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1569_, 0, _res.v0);
}
lean_dec(v___y_1566_);
lean_dec_ref(v___y_1565_);
lean_dec(v___y_1564_);
lean_dec_ref(v___y_1563_);
lean_dec(v___y_1562_);
lean_dec_ref(v___y_1561_);
lean_dec(v___y_1560_);
lean_dec_ref(v___y_1559_);
lean_dec(v___y_1558_);
lean_dec(v___y_1557_);
lean_dec_ref(v___y_1556_);
return v_res_1569_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; 
v___x_1571_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__0));
v___x_1572_ = l_Lean_stringToMessageData(v___x_1571_);
return v___x_1572_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg(lean_object* v_upperBound_1573_, lean_object* v___x_1574_, lean_object* v_dsimpMethods_1575_, lean_object* v_dsimpConfig_1576_, lean_object* v_simpMethods_1577_, lean_object* v_simpConfig_1578_, lean_object* v_a_1579_, lean_object* v_b_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_){
_start:
{
lean_object* v___y_1594_; uint8_t v___x_1605_; 
v___x_1605_ = lean_nat_dec_lt(v_a_1579_, v_upperBound_1573_);
if (v___x_1605_ == 0)
{
uint8_t v_tag_1606_; 
lean_dec(v_a_1579_);
lean_dec_ref(v_simpConfig_1578_);
lean_dec_ref(v_simpMethods_1577_);
lean_dec_ref(v_dsimpConfig_1576_);
lean_dec_ref(v_dsimpMethods_1575_);
v_tag_1606_ = 0;
struct lean_results_1 _res = {v_b_1580_, v_tag_1606_};
return _res;
}
else
{
lean_object* v_snd_1607_; lean_object* v___x_1609_; uint8_t v_isShared_1610_; uint8_t v_isSharedCheck_1657_; 
v_snd_1607_ = lean_ctor_get(v_b_1580_, 1);
v_isSharedCheck_1657_ = !lean_is_exclusive(v_b_1580_);
if (v_isSharedCheck_1657_ == 0)
{
lean_object* v_unused_1658_; 
v_unused_1658_ = lean_ctor_get(v_b_1580_, 0);
lean_dec(v_unused_1658_);
v___x_1609_ = v_b_1580_;
v_isShared_1610_ = v_isSharedCheck_1657_;
goto v_resetjp_1608_;
}
else
{
lean_inc(v_snd_1607_);
lean_dec(v_b_1580_);
v___x_1609_ = lean_box(0);
v_isShared_1610_ = v_isSharedCheck_1657_;
goto v_resetjp_1608_;
}
v_resetjp_1608_:
{
lean_object* v___x_1611_; lean_object* v___x_1612_; uint8_t v___x_1613_; lean_object* v___y_1614_; uint8_t v___y_1615_; 
v___x_1611_ = lean_box(0);
v___x_1612_ = lean_array_fget_borrowed(v___x_1574_, v_a_1579_);
v___x_1613_ = 0;
lean_inc(v___x_1612_);
lean_inc_ref(v_dsimpConfig_1576_);
lean_inc_ref(v_dsimpMethods_1575_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(v___x_1613_, v_dsimpMethods_1575_, v_dsimpConfig_1576_, v___x_1612_, v___y_1582_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_);
v___y_1614_ = _res.v0;
v___y_1615_ = _res.v1;
}
if (v___y_1615_ == 0)
{
uint8_t v___x_1616_; lean_object* v___y_1617_; uint8_t v___y_1618_; 
v___x_1616_ = 0;
lean_inc_ref(v_simpConfig_1578_);
lean_inc_ref(v_simpMethods_1577_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg(v___x_1616_, v_simpMethods_1577_, v_simpConfig_1578_, v___y_1614_, v___y_1582_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_);
v___y_1617_ = _res.v0;
v___y_1618_ = _res.v1;
}
if (v___y_1618_ == 0)
{
lean_object* v_type_1619_; lean_object* v_value_1620_; uint8_t v___x_1621_; 
v_type_1619_ = lean_ctor_get(v___y_1617_, 1);
v_value_1620_ = lean_ctor_get(v___y_1617_, 2);
v___x_1621_ = l_Lean_Expr_isFalse(v_type_1619_);
if (v___x_1621_ == 0)
{
lean_object* v_type_1622_; lean_object* v___f_1623_; uint8_t v___x_1624_; 
lean_del_object(v___x_1609_);
v_type_1622_ = lean_ctor_get(v___x_1612_, 1);
lean_inc(v___y_1617_);
lean_inc(v_snd_1607_);
v___f_1623_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__0___boxed), 16, 3);
lean_closure_set(v___f_1623_, 0, v_snd_1607_);
lean_closure_set(v___f_1623_, 1, v___y_1617_);
lean_closure_set(v___f_1623_, 2, v___x_1611_);
v___x_1624_ = lean_expr_eqv(v_type_1622_, v_type_1619_);
if (v___x_1624_ == 0)
{
lean_object* v_toCold_1625_; lean_object* v_options_1626_; lean_object* v_inheritedTraceOptions_1627_; uint8_t v_hasTrace_1628_; 
lean_inc_ref(v_type_1619_);
lean_dec(v___y_1617_);
lean_dec(v_snd_1607_);
v_toCold_1625_ = lean_ctor_get(v___y_1590_, 0);
v_options_1626_ = lean_ctor_get(v_toCold_1625_, 2);
v_inheritedTraceOptions_1627_ = lean_ctor_get(v_toCold_1625_, 11);
v_hasTrace_1628_ = lean_ctor_get_uint8(v_options_1626_, sizeof(void*)*1);
if (v_hasTrace_1628_ == 0)
{
lean_dec_ref(v_type_1619_);
goto v___jp_1629_;
}
else
{
lean_object* v___x_1632_; lean_object* v___x_1633_; uint8_t v___x_1634_; 
v___x_1632_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2));
v___x_1633_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5);
v___x_1634_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1627_, v_options_1626_, v___x_1633_);
if (v___x_1634_ == 0)
{
lean_dec_ref(v_type_1619_);
goto v___jp_1629_;
}
else
{
lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___y_1640_; uint8_t v___y_1641_; 
lean_inc_ref(v_type_1622_);
v___x_1635_ = l_Lean_MessageData_ofExpr(v_type_1622_);
v___x_1636_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__1);
v___x_1637_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1637_, 0, v___x_1635_);
lean_ctor_set(v___x_1637_, 1, v___x_1636_);
v___x_1638_ = l_Lean_MessageData_ofExpr(v_type_1619_);
v___x_1639_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1639_, 0, v___x_1637_);
lean_ctor_set(v___x_1639_, 1, v___x_1638_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg(v___x_1632_, v___x_1639_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_);
v___y_1640_ = _res.v0;
v___y_1641_ = _res.v1;
}
if (v___y_1641_ == 0)
{
lean_object* v___x_1642_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__1(v___x_1605_, v___f_1623_, v___y_1640_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_);
v___x_1642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1642_, 0, _res.v0);
}
v___y_1594_ = v___x_1642_;
goto v___jp_1593_;
}
else
{
uint8_t v_tag_1643_; 
lean_dec_ref(v___f_1623_);
lean_dec(v_a_1579_);
lean_dec_ref(v_simpConfig_1578_);
lean_dec_ref(v_simpMethods_1577_);
lean_dec_ref(v_dsimpConfig_1576_);
lean_dec_ref(v_dsimpMethods_1575_);
v_tag_1643_ = 1;
struct lean_results_1 _res = {v___y_1640_, v_tag_1643_};
return _res;
}
}
}
v___jp_1629_:
{
lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1630_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__1(v___x_1605_, v___f_1623_, v___x_1630_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_);
v___x_1631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1631_, 0, _res.v0);
}
v___y_1594_ = v___x_1631_;
goto v___jp_1593_;
}
}
else
{
lean_object* v___x_1644_; lean_object* v___x_1645_; 
lean_dec_ref(v___f_1623_);
v___x_1644_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__0(v_snd_1607_, v___y_1617_, v___x_1611_, v___x_1644_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_);
v___x_1645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1645_, 0, _res.v0);
}
v___y_1594_ = v___x_1645_;
goto v___jp_1593_;
}
}
else
{
lean_object* v___y_1646_; uint8_t v___y_1647_; 
lean_inc_ref(v_value_1620_);
lean_dec(v___y_1617_);
lean_dec(v_a_1579_);
lean_dec_ref(v_simpConfig_1578_);
lean_dec_ref(v_simpMethods_1577_);
lean_dec_ref(v_dsimpConfig_1576_);
lean_dec_ref(v_dsimpMethods_1575_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(v_value_1620_, v___y_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_);
v___y_1646_ = _res.v0;
v___y_1647_ = _res.v1;
}
if (v___y_1647_ == 0)
{
lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1651_; 
lean_dec(v___y_1646_);
v___x_1648_ = lean_box(v___x_1605_);
v___x_1649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1649_, 0, v___x_1648_);
if (v_isShared_1610_ == 0)
{
lean_ctor_set(v___x_1609_, 0, v___x_1649_);
v___x_1651_ = v___x_1609_;
goto v_reusejp_1650_;
}
else
{
lean_object* v_reuseFailAlloc_1653_; 
v_reuseFailAlloc_1653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1653_, 0, v___x_1649_);
lean_ctor_set(v_reuseFailAlloc_1653_, 1, v_snd_1607_);
v___x_1651_ = v_reuseFailAlloc_1653_;
goto v_reusejp_1650_;
}
v_reusejp_1650_:
{
uint8_t v_tag_1652_; 
v_tag_1652_ = 0;
struct lean_results_1 _res = {v___x_1651_, v_tag_1652_};
return _res;
}
}
else
{
uint8_t v_tag_1654_; 
lean_del_object(v___x_1609_);
lean_dec(v_snd_1607_);
v_tag_1654_ = 1;
struct lean_results_1 _res = {v___y_1646_, v_tag_1654_};
return _res;
}
}
}
else
{
uint8_t v_tag_1655_; 
lean_del_object(v___x_1609_);
lean_dec(v_snd_1607_);
lean_dec(v_a_1579_);
lean_dec_ref(v_simpConfig_1578_);
lean_dec_ref(v_simpMethods_1577_);
lean_dec_ref(v_dsimpConfig_1576_);
lean_dec_ref(v_dsimpMethods_1575_);
v_tag_1655_ = 1;
struct lean_results_1 _res = {v___y_1617_, v_tag_1655_};
return _res;
}
}
else
{
uint8_t v_tag_1656_; 
lean_del_object(v___x_1609_);
lean_dec(v_snd_1607_);
lean_dec(v_a_1579_);
lean_dec_ref(v_simpConfig_1578_);
lean_dec_ref(v_simpMethods_1577_);
lean_dec_ref(v_dsimpConfig_1576_);
lean_dec_ref(v_dsimpMethods_1575_);
v_tag_1656_ = 1;
struct lean_results_1 _res = {v___y_1614_, v_tag_1656_};
return _res;
}
}
}
v___jp_1593_:
{
if (lean_ptr_tag(v___y_1594_) == 0)
{
lean_object* v_a_1595_; 
v_a_1595_ = lean_ctor_get(v___y_1594_, 0);
lean_inc(v_a_1595_);
lean_dec_ref_known(v___y_1594_, 1);
if (lean_obj_tag(v_a_1595_) == 0)
{
lean_object* v_a_1596_; uint8_t v_tag_1597_; 
lean_dec(v_a_1579_);
lean_dec_ref(v_simpConfig_1578_);
lean_dec_ref(v_simpMethods_1577_);
lean_dec_ref(v_dsimpConfig_1576_);
lean_dec_ref(v_dsimpMethods_1575_);
v_a_1596_ = lean_ctor_get(v_a_1595_, 0);
lean_inc(v_a_1596_);
lean_dec_ref_known(v_a_1595_, 1);
v_tag_1597_ = 0;
struct lean_results_1 _res = {v_a_1596_, v_tag_1597_};
return _res;
}
else
{
lean_object* v_a_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; 
v_a_1598_ = lean_ctor_get(v_a_1595_, 0);
lean_inc(v_a_1598_);
lean_dec_ref_known(v_a_1595_, 1);
v___x_1599_ = lean_unsigned_to_nat(1u);
v___x_1600_ = lean_nat_add(v_a_1579_, v___x_1599_);
lean_dec(v_a_1579_);
v_a_1579_ = v___x_1600_;
v_b_1580_ = v_a_1598_;
goto _start;
}
}
else
{
lean_object* v_a_1603_; uint8_t v_tag_1604_; 
lean_dec(v_a_1579_);
lean_dec_ref(v_simpConfig_1578_);
lean_dec_ref(v_simpMethods_1577_);
lean_dec_ref(v_dsimpConfig_1576_);
lean_dec_ref(v_dsimpMethods_1575_);
v_a_1603_ = lean_ctor_get(v___y_1594_, 0);
lean_inc(v_a_1603_);
lean_dec_ref_known(v___y_1594_, 1);
v_tag_1604_ = 1;
struct lean_results_1 _res = {v_a_1603_, v_tag_1604_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_upperBound_1659_ = _args[0];
lean_object* v___x_1660_ = _args[1];
lean_object* v_dsimpMethods_1661_ = _args[2];
lean_object* v_dsimpConfig_1662_ = _args[3];
lean_object* v_simpMethods_1663_ = _args[4];
lean_object* v_simpConfig_1664_ = _args[5];
lean_object* v_a_1665_ = _args[6];
lean_object* v_b_1666_ = _args[7];
lean_object* v___y_1667_ = _args[8];
lean_object* v___y_1668_ = _args[9];
lean_object* v___y_1669_ = _args[10];
lean_object* v___y_1670_ = _args[11];
lean_object* v___y_1671_ = _args[12];
lean_object* v___y_1672_ = _args[13];
lean_object* v___y_1673_ = _args[14];
lean_object* v___y_1674_ = _args[15];
lean_object* v___y_1675_ = _args[16];
lean_object* v___y_1676_ = _args[17];
lean_object* v___y_1677_ = _args[18];
lean_object* v___y_1678_ = _args[19];
_start:
{
lean_object* v_res_1679_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg(v_upperBound_1659_, v___x_1660_, v_dsimpMethods_1661_, v_dsimpConfig_1662_, v_simpMethods_1663_, v_simpConfig_1664_, v_a_1665_, v_b_1666_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_);
v_res_1679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1679_, 0, _res.v0);
}
lean_dec(v___y_1677_);
lean_dec_ref(v___y_1676_);
lean_dec(v___y_1675_);
lean_dec_ref(v___y_1674_);
lean_dec(v___y_1673_);
lean_dec_ref(v___y_1672_);
lean_dec(v___y_1671_);
lean_dec_ref(v___y_1670_);
lean_dec(v___y_1669_);
lean_dec(v___y_1668_);
lean_dec_ref(v___y_1667_);
lean_dec_ref(v___x_1660_);
lean_dec(v_upperBound_1659_);
return v_res_1679_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___lam__0(lean_object* v_dsimpMethods_1680_, lean_object* v_dsimpConfig_1681_, lean_object* v_simpMethods_1682_, lean_object* v_simpConfig_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_){
_start:
{
lean_object* v___x_1696_; lean_object* v_hypotheses_1697_; lean_object* v___x_1698_; lean_object* v_newHyps_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___y_1703_; uint8_t v___y_1704_; 
v___x_1696_ = lean_st_ref_get(v___y_1685_);
v_hypotheses_1697_ = lean_ctor_get(v___x_1696_, 3);
lean_inc_ref(v_hypotheses_1697_);
lean_dec(v___x_1696_);
v___x_1698_ = lean_array_get_size(v_hypotheses_1697_);
v_newHyps_1699_ = lean_mk_empty_array_with_capacity(v___x_1698_);
v___x_1700_ = lean_unsigned_to_nat(0u);
v___x_1701_ = lean_box(0);
v___x_1702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1702_, 0, v___x_1701_);
lean_ctor_set(v___x_1702_, 1, v_newHyps_1699_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg(v___x_1698_, v_hypotheses_1697_, v_dsimpMethods_1680_, v_dsimpConfig_1681_, v_simpMethods_1682_, v_simpConfig_1683_, v___x_1700_, v___x_1702_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_);
v___y_1703_ = _res.v0;
v___y_1704_ = _res.v1;
}
lean_dec_ref(v_hypotheses_1697_);
if (v___y_1704_ == 0)
{
lean_object* v_fst_1705_; 
v_fst_1705_ = lean_ctor_get(v___y_1703_, 0);
if (!lean_is_scalar(v_fst_1705_))
{
lean_object* v_val_1725_; uint8_t v_tag_1726_; 
lean_inc_ref(v_fst_1705_);
lean_dec(v___y_1703_);
v_val_1725_ = lean_ctor_get(v_fst_1705_, 0);
lean_inc(v_val_1725_);
lean_dec_ref_known(v_fst_1705_, 1);
v_tag_1726_ = 0;
struct lean_results_1 _res = {v_val_1725_, v_tag_1726_};
return _res;
}
else
{
lean_object* v_snd_1706_; lean_object* v___x_1707_; lean_object* v_caches_1708_; lean_object* v_typeAnalysis_1709_; lean_object* v_target_1710_; uint8_t v_didChange_1711_; lean_object* v_eprBvProblem_1712_; lean_object* v___x_1714_; uint8_t v_isShared_1715_; uint8_t v_isSharedCheck_1723_; 
v_snd_1706_ = lean_ctor_get(v___y_1703_, 1);
lean_inc(v_snd_1706_);
lean_dec(v___y_1703_);
v___x_1707_ = lean_st_ref_take(v___y_1685_);
v_caches_1708_ = lean_ctor_get(v___x_1707_, 0);
v_typeAnalysis_1709_ = lean_ctor_get(v___x_1707_, 1);
v_target_1710_ = lean_ctor_get(v___x_1707_, 2);
v_didChange_1711_ = lean_ctor_get_uint8(v___x_1707_, sizeof(void*)*5);
v_eprBvProblem_1712_ = lean_ctor_get(v___x_1707_, 4);
v_isSharedCheck_1723_ = !lean_is_exclusive(v___x_1707_);
if (v_isSharedCheck_1723_ == 0)
{
lean_object* v_unused_1724_; 
v_unused_1724_ = lean_ctor_get(v___x_1707_, 3);
lean_dec(v_unused_1724_);
v___x_1714_ = v___x_1707_;
v_isShared_1715_ = v_isSharedCheck_1723_;
goto v_resetjp_1713_;
}
else
{
lean_inc(v_eprBvProblem_1712_);
lean_inc(v_target_1710_);
lean_inc(v_typeAnalysis_1709_);
lean_inc(v_caches_1708_);
lean_dec(v___x_1707_);
v___x_1714_ = lean_box(0);
v_isShared_1715_ = v_isSharedCheck_1723_;
goto v_resetjp_1713_;
}
v_resetjp_1713_:
{
lean_object* v___x_1717_; 
if (v_isShared_1715_ == 0)
{
lean_ctor_set(v___x_1714_, 3, v_snd_1706_);
v___x_1717_ = v___x_1714_;
goto v_reusejp_1716_;
}
else
{
lean_object* v_reuseFailAlloc_1722_; 
v_reuseFailAlloc_1722_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1722_, 0, v_caches_1708_);
lean_ctor_set(v_reuseFailAlloc_1722_, 1, v_typeAnalysis_1709_);
lean_ctor_set(v_reuseFailAlloc_1722_, 2, v_target_1710_);
lean_ctor_set(v_reuseFailAlloc_1722_, 3, v_snd_1706_);
lean_ctor_set(v_reuseFailAlloc_1722_, 4, v_eprBvProblem_1712_);
lean_ctor_set_uint8(v_reuseFailAlloc_1722_, sizeof(void*)*5, v_didChange_1711_);
v___x_1717_ = v_reuseFailAlloc_1722_;
goto v_reusejp_1716_;
}
v_reusejp_1716_:
{
lean_object* v___x_1718_; uint8_t v___x_1719_; uint8_t v_tag_1720_; lean_object* v___x_1721_; 
v___x_1718_ = lean_st_ref_put(v___y_1685_, v___x_1717_);
v___x_1719_ = 0;
v_tag_1720_ = 0;
v___x_1721_ = lean_box(v___x_1719_);
struct lean_results_1 _res = {v___x_1721_, v_tag_1720_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1727_; 
v_tag_1727_ = 1;
struct lean_results_1 _res = {v___y_1703_, v_tag_1727_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___lam__0___boxed(lean_object* v_dsimpMethods_1728_, lean_object* v_dsimpConfig_1729_, lean_object* v_simpMethods_1730_, lean_object* v_simpConfig_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_){
_start:
{
lean_object* v_res_1744_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___lam__0(v_dsimpMethods_1728_, v_dsimpConfig_1729_, v_simpMethods_1730_, v_simpConfig_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_);
v_res_1744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1744_, 0, _res.v0);
}
lean_dec(v___y_1742_);
lean_dec_ref(v___y_1741_);
lean_dec(v___y_1740_);
lean_dec_ref(v___y_1739_);
lean_dec(v___y_1738_);
lean_dec_ref(v___y_1737_);
lean_dec(v___y_1736_);
lean_dec_ref(v___y_1735_);
lean_dec(v___y_1734_);
lean_dec(v___y_1733_);
lean_dec_ref(v___y_1732_);
return v_res_1744_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0(lean_object* v_upperBound_1755_, lean_object* v___x_1756_, lean_object* v_dsimpMethods_1757_, lean_object* v_dsimpConfig_1758_, lean_object* v_simpMethods_1759_, lean_object* v_simpConfig_1760_, lean_object* v_inst_1761_, lean_object* v_R_1762_, lean_object* v_a_1763_, lean_object* v_b_1764_, lean_object* v_c_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg(v_upperBound_1755_, v___x_1756_, v_dsimpMethods_1757_, v_dsimpConfig_1758_, v_simpMethods_1759_, v_simpConfig_1760_, v_a_1763_, v_b_1764_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_, v___y_1772_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___boxed(lean_object** _args){
lean_object* v_upperBound_1780_ = _args[0];
lean_object* v___x_1781_ = _args[1];
lean_object* v_dsimpMethods_1782_ = _args[2];
lean_object* v_dsimpConfig_1783_ = _args[3];
lean_object* v_simpMethods_1784_ = _args[4];
lean_object* v_simpConfig_1785_ = _args[5];
lean_object* v_inst_1786_ = _args[6];
lean_object* v_R_1787_ = _args[7];
lean_object* v_a_1788_ = _args[8];
lean_object* v_b_1789_ = _args[9];
lean_object* v_c_1790_ = _args[10];
lean_object* v___y_1791_ = _args[11];
lean_object* v___y_1792_ = _args[12];
lean_object* v___y_1793_ = _args[13];
lean_object* v___y_1794_ = _args[14];
lean_object* v___y_1795_ = _args[15];
lean_object* v___y_1796_ = _args[16];
lean_object* v___y_1797_ = _args[17];
lean_object* v___y_1798_ = _args[18];
lean_object* v___y_1799_ = _args[19];
lean_object* v___y_1800_ = _args[20];
lean_object* v___y_1801_ = _args[21];
lean_object* v___y_1802_ = _args[22];
_start:
{
lean_object* v_res_1803_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0(v_upperBound_1780_, v___x_1781_, v_dsimpMethods_1782_, v_dsimpConfig_1783_, v_simpMethods_1784_, v_simpConfig_1785_, v_inst_1786_, v_R_1787_, v_a_1788_, v_b_1789_, v_c_1790_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_);
v_res_1803_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1803_, 0, _res.v0);
}
lean_dec(v___y_1801_);
lean_dec_ref(v___y_1800_);
lean_dec(v___y_1799_);
lean_dec_ref(v___y_1798_);
lean_dec(v___y_1797_);
lean_dec_ref(v___y_1796_);
lean_dec(v___y_1795_);
lean_dec_ref(v___y_1794_);
lean_dec(v___y_1793_);
lean_dec(v___y_1792_);
lean_dec_ref(v___y_1791_);
lean_dec_ref(v___x_1781_);
lean_dec(v_upperBound_1780_);
return v_res_1803_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Rewrite(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_EvalGround(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_DSimp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Forall(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_ControlFlow(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Rewrite(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_EvalGround(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_DSimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Forall(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_ControlFlow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Rewrite(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_Simproc(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Rewrite(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_EvalGround(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_DSimp(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Forall(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_ControlFlow(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize_Rewrite(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_EvalGround(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_DSimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Forall(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_ControlFlow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_Normalize_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_Normalize_Rewrite(builtin);
}
#ifdef __cplusplus
}
#endif
