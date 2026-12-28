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
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_simpControl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Sym_Simp_evalGround___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Sym_Simp_EvalGround_0__Lean_Meta_Sym_Simp_evalGroundCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_Result_withContextDependent(lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_DSimp_beta___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteDsimproc___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_DSimp_zeta___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_DSimp_evalGround___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFalse(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteSimproc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_Theorems_rewrite(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Tactic_BVDecide_bvNormalizeExt;
lean_object* l_Lean_Meta_Sym_Simp_SymSimpExtension_getTheorems___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_mkDischargerFromSimproc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__4___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "rewriteRules simproc statistics:"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__1_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "BVDecide"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__2_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__3_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ofProp"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__1_value),LEAN_SCALAR_PTR_LITERAL(77, 161, 28, 104, 237, 118, 82, 71)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__2_value),LEAN_SCALAR_PTR_LITERAL(160, 152, 89, 246, 197, 180, 246, 240)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__5_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__3_value),LEAN_SCALAR_PTR_LITERAL(189, 0, 62, 153, 37, 253, 54, 88)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__5_value_aux_3),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__4_value),LEAN_SCALAR_PTR_LITERAL(153, 71, 30, 209, 57, 12, 129, 48)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__8___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6_spec__7(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__9___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___boxed(lean_object**);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "bv"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__8(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__1_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__2___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__2_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__3___boxed, .m_arity = 13, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__2_value)} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__3_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__4___boxed, .m_arity = 13, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__3_value)} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__4_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___boxed, .m_arity = 12, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(255) << 1) | 1)),((lean_object*)(((size_t)(65536) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__6_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_evalGround___boxed, .m_arity = 12, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__6_value)} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__7_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_mkDischargerFromSimproc___boxed, .m_arity = 12, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__7_value)} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__9;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__10;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__11;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(255) << 1) | 1)),((lean_object*)(((size_t)(65536) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__12 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__12_value;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__8___boxed, .m_arity = 13, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__12_value),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__4_value)} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__13 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__13_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__13_value),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__14 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__14_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__15 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__15_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "  ==>  "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__1;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg___lam__0(lean_object* v_x_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_){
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
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg___lam__0___boxed(lean_object* v_x_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_){
_start:
{
lean_object* v_res_28_; 
v_res_28_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg___lam__0(v_x_15_, v___y_16_, v___y_17_, v___y_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_);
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
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg(lean_object* v_mvarId_29_, lean_object* v_x_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
lean_object* v___f_43_; lean_object* v___x_44_; 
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
v___x_44_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_29_, v___f_43_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
if (lean_ptr_tag(v___x_44_) == 0)
{
return v___x_44_;
}
else
{
lean_object* v_a_45_; lean_object* v___x_47_; uint8_t v_isShared_48_; uint8_t v_isSharedCheck_52_; 
v_a_45_ = lean_ctor_get(v___x_44_, 0);
v_isSharedCheck_52_ = !lean_is_exclusive(v___x_44_);
if (v_isSharedCheck_52_ == 0)
{
v___x_47_ = v___x_44_;
v_isShared_48_ = v_isSharedCheck_52_;
goto v_resetjp_46_;
}
else
{
lean_inc(v_a_45_);
lean_dec(v___x_44_);
v___x_47_ = lean_box(0);
v_isShared_48_ = v_isSharedCheck_52_;
goto v_resetjp_46_;
}
v_resetjp_46_:
{
lean_object* v___x_50_; 
if (v_isShared_48_ == 0)
{
v___x_50_ = v___x_47_;
goto v_reusejp_49_;
}
else
{
lean_object* v_reuseFailAlloc_51_; 
v_reuseFailAlloc_51_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_51_, 0, v_a_45_);
v___x_50_ = v_reuseFailAlloc_51_;
goto v_reusejp_49_;
}
v_reusejp_49_:
{
return v___x_50_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg___boxed(lean_object* v_mvarId_53_, lean_object* v_x_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_){
_start:
{
lean_object* v_res_67_; 
v_res_67_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg(v_mvarId_53_, v_x_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_);
lean_dec(v___y_65_);
lean_dec_ref(v___y_64_);
lean_dec(v___y_63_);
lean_dec_ref(v___y_62_);
lean_dec(v___y_61_);
lean_dec_ref(v___y_60_);
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
lean_dec(v___y_57_);
lean_dec(v___y_56_);
lean_dec_ref(v___y_55_);
return v_res_67_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0(lean_object* v_00_u03b1_68_, lean_object* v_mvarId_69_, lean_object* v_x_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_){
_start:
{
lean_object* v___x_83_; 
v___x_83_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg(v_mvarId_69_, v_x_70_, v___y_71_, v___y_72_, v___y_73_, v___y_74_, v___y_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_, v___y_80_, v___y_81_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___boxed(lean_object* v_00_u03b1_84_, lean_object* v_mvarId_85_, lean_object* v_x_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
lean_object* v_res_99_; 
v_res_99_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0(v_00_u03b1_84_, v_mvarId_85_, v_x_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_);
lean_dec(v___y_97_);
lean_dec_ref(v___y_96_);
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
lean_dec(v___y_93_);
lean_dec_ref(v___y_92_);
lean_dec(v___y_91_);
lean_dec_ref(v___y_90_);
lean_dec(v___y_89_);
lean_dec(v___y_88_);
lean_dec_ref(v___y_87_);
return v_res_99_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_100_ = lean_unsigned_to_nat(32u);
v___x_101_ = lean_mk_empty_array_with_capacity(v___x_100_);
v___x_102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_102_, 0, v___x_101_);
return v___x_102_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__1(void){
_start:
{
size_t v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_103_ = ((size_t)5ULL);
v___x_104_ = lean_unsigned_to_nat(0u);
v___x_105_ = lean_unsigned_to_nat(32u);
v___x_106_ = lean_mk_empty_array_with_capacity(v___x_105_);
v___x_107_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__0);
v___x_108_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_108_, 0, v___x_107_);
lean_ctor_set(v___x_108_, 1, v___x_106_);
lean_ctor_set(v___x_108_, 2, v___x_104_);
lean_ctor_set(v___x_108_, 3, v___x_104_);
lean_ctor_set_usize(v___x_108_, 4, v___x_103_);
return v___x_108_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg(lean_object* v___y_109_){
_start:
{
lean_object* v___x_111_; lean_object* v_traceState_112_; lean_object* v_traces_113_; lean_object* v___x_114_; lean_object* v_traceState_115_; lean_object* v_env_116_; lean_object* v_nextMacroScope_117_; lean_object* v_ngen_118_; lean_object* v_auxDeclNGen_119_; lean_object* v_cache_120_; lean_object* v_recordedDeps_121_; lean_object* v_messages_122_; lean_object* v_infoState_123_; lean_object* v_snapshotTasks_124_; lean_object* v___x_126_; uint8_t v_isShared_127_; uint8_t v_isSharedCheck_143_; 
v___x_111_ = lean_st_ref_get(v___y_109_);
v_traceState_112_ = lean_ctor_get(v___x_111_, 4);
lean_inc_ref(v_traceState_112_);
lean_dec(v___x_111_);
v_traces_113_ = lean_ctor_get(v_traceState_112_, 0);
lean_inc_ref(v_traces_113_);
lean_dec_ref(v_traceState_112_);
v___x_114_ = lean_st_ref_take(v___y_109_);
v_traceState_115_ = lean_ctor_get(v___x_114_, 4);
v_env_116_ = lean_ctor_get(v___x_114_, 0);
v_nextMacroScope_117_ = lean_ctor_get(v___x_114_, 1);
v_ngen_118_ = lean_ctor_get(v___x_114_, 2);
v_auxDeclNGen_119_ = lean_ctor_get(v___x_114_, 3);
v_cache_120_ = lean_ctor_get(v___x_114_, 5);
v_recordedDeps_121_ = lean_ctor_get(v___x_114_, 6);
v_messages_122_ = lean_ctor_get(v___x_114_, 7);
v_infoState_123_ = lean_ctor_get(v___x_114_, 8);
v_snapshotTasks_124_ = lean_ctor_get(v___x_114_, 9);
v_isSharedCheck_143_ = !lean_is_exclusive(v___x_114_);
if (v_isSharedCheck_143_ == 0)
{
v___x_126_ = v___x_114_;
v_isShared_127_ = v_isSharedCheck_143_;
goto v_resetjp_125_;
}
else
{
lean_inc(v_snapshotTasks_124_);
lean_inc(v_infoState_123_);
lean_inc(v_messages_122_);
lean_inc(v_recordedDeps_121_);
lean_inc(v_cache_120_);
lean_inc(v_traceState_115_);
lean_inc(v_auxDeclNGen_119_);
lean_inc(v_ngen_118_);
lean_inc(v_nextMacroScope_117_);
lean_inc(v_env_116_);
lean_dec(v___x_114_);
v___x_126_ = lean_box(0);
v_isShared_127_ = v_isSharedCheck_143_;
goto v_resetjp_125_;
}
v_resetjp_125_:
{
uint64_t v_tid_128_; lean_object* v___x_130_; uint8_t v_isShared_131_; uint8_t v_isSharedCheck_141_; 
v_tid_128_ = lean_ctor_get_uint64(v_traceState_115_, sizeof(void*)*1);
v_isSharedCheck_141_ = !lean_is_exclusive(v_traceState_115_);
if (v_isSharedCheck_141_ == 0)
{
lean_object* v_unused_142_; 
v_unused_142_ = lean_ctor_get(v_traceState_115_, 0);
lean_dec(v_unused_142_);
v___x_130_ = v_traceState_115_;
v_isShared_131_ = v_isSharedCheck_141_;
goto v_resetjp_129_;
}
else
{
lean_dec(v_traceState_115_);
v___x_130_ = lean_box(0);
v_isShared_131_ = v_isSharedCheck_141_;
goto v_resetjp_129_;
}
v_resetjp_129_:
{
lean_object* v___x_132_; lean_object* v___x_134_; 
v___x_132_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___closed__1);
if (v_isShared_131_ == 0)
{
lean_ctor_set(v___x_130_, 0, v___x_132_);
v___x_134_ = v___x_130_;
goto v_reusejp_133_;
}
else
{
lean_object* v_reuseFailAlloc_140_; 
v_reuseFailAlloc_140_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_140_, 0, v___x_132_);
lean_ctor_set_uint64(v_reuseFailAlloc_140_, sizeof(void*)*1, v_tid_128_);
v___x_134_ = v_reuseFailAlloc_140_;
goto v_reusejp_133_;
}
v_reusejp_133_:
{
lean_object* v___x_136_; 
if (v_isShared_127_ == 0)
{
lean_ctor_set(v___x_126_, 4, v___x_134_);
v___x_136_ = v___x_126_;
goto v_reusejp_135_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v_env_116_);
lean_ctor_set(v_reuseFailAlloc_139_, 1, v_nextMacroScope_117_);
lean_ctor_set(v_reuseFailAlloc_139_, 2, v_ngen_118_);
lean_ctor_set(v_reuseFailAlloc_139_, 3, v_auxDeclNGen_119_);
lean_ctor_set(v_reuseFailAlloc_139_, 4, v___x_134_);
lean_ctor_set(v_reuseFailAlloc_139_, 5, v_cache_120_);
lean_ctor_set(v_reuseFailAlloc_139_, 6, v_recordedDeps_121_);
lean_ctor_set(v_reuseFailAlloc_139_, 7, v_messages_122_);
lean_ctor_set(v_reuseFailAlloc_139_, 8, v_infoState_123_);
lean_ctor_set(v_reuseFailAlloc_139_, 9, v_snapshotTasks_124_);
v___x_136_ = v_reuseFailAlloc_139_;
goto v_reusejp_135_;
}
v_reusejp_135_:
{
lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_137_ = lean_st_ref_put(v___y_109_, v___x_136_);
v___x_138_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_138_, 0, v_traces_113_);
return v___x_138_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg___boxed(lean_object* v___y_144_, lean_object* v___y_145_){
_start:
{
lean_object* v_res_146_; 
v_res_146_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg(v___y_144_);
lean_dec(v___y_144_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3(lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_){
_start:
{
lean_object* v___x_159_; 
v___x_159_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg(v___y_157_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___boxed(lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_){
_start:
{
lean_object* v_res_172_; 
v_res_172_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3(v___y_160_, v___y_161_, v___y_162_, v___y_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_, v___y_170_);
lean_dec(v___y_170_);
lean_dec_ref(v___y_169_);
lean_dec(v___y_168_);
lean_dec_ref(v___y_167_);
lean_dec(v___y_166_);
lean_dec_ref(v___y_165_);
lean_dec(v___y_164_);
lean_dec_ref(v___y_163_);
lean_dec(v___y_162_);
lean_dec(v___y_161_);
lean_dec_ref(v___y_160_);
return v_res_172_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__4(lean_object* v_opts_173_, lean_object* v_opt_174_){
_start:
{
lean_object* v_name_175_; lean_object* v_defValue_176_; lean_object* v_map_177_; lean_object* v___x_178_; 
v_name_175_ = lean_ctor_get(v_opt_174_, 0);
v_defValue_176_ = lean_ctor_get(v_opt_174_, 1);
v_map_177_ = lean_ctor_get(v_opts_173_, 0);
v___x_178_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_177_, v_name_175_);
if (!lean_is_scalar(v___x_178_))
{
lean_object* v_val_180_; 
v_val_180_ = lean_ctor_get(v___x_178_, 0);
lean_inc(v_val_180_);
lean_dec_ref_known(v___x_178_, 1);
if (lean_obj_tag(v_val_180_) == 1)
{
uint8_t v_v_181_; 
v_v_181_ = lean_ctor_get_uint8(v_val_180_, 0);
lean_dec_ref_known(v_val_180_, 0);
return v_v_181_;
}
else
{
uint8_t v___x_182_; 
lean_dec(v_val_180_);
v___x_182_ = lean_unbox(v_defValue_176_);
return v___x_182_;
}
}
else
{
uint8_t v___x_179_; 
v___x_179_ = lean_unbox(v_defValue_176_);
return v___x_179_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__4___boxed(lean_object* v_opts_183_, lean_object* v_opt_184_){
_start:
{
uint8_t v_res_185_; lean_object* v_r_186_; 
v_res_185_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__4(v_opts_183_, v_opt_184_);
lean_dec_ref(v_opt_184_);
lean_dec_ref(v_opts_183_);
v_r_186_ = lean_box(v_res_185_);
return v_r_186_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_190_; lean_object* v___x_191_; 
v___x_190_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__1));
v___x_191_ = l_Lean_MessageData_ofFormat(v___x_190_);
return v___x_191_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0(lean_object* v_x_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_){
_start:
{
lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_205_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__2, &l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___closed__2);
v___x_206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_206_, 0, v___x_205_);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0___boxed(lean_object* v_x_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_){
_start:
{
lean_object* v_res_220_; 
v_res_220_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__0(v_x_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_, v___y_212_, v___y_213_, v___y_214_, v___y_215_, v___y_216_, v___y_217_, v___y_218_);
lean_dec(v___y_218_);
lean_dec_ref(v___y_217_);
lean_dec(v___y_216_);
lean_dec_ref(v___y_215_);
lean_dec(v___y_214_);
lean_dec_ref(v___y_213_);
lean_dec(v___y_212_);
lean_dec_ref(v___y_211_);
lean_dec(v___y_210_);
lean_dec(v___y_209_);
lean_dec_ref(v___y_208_);
lean_dec_ref(v_x_207_);
return v_res_220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1(lean_object* v_x_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_){
_start:
{
lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_234_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1___closed__0));
v___x_235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_235_, 0, v___x_234_);
return v___x_235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1___boxed(lean_object* v_x_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_){
_start:
{
lean_object* v_res_247_; 
v_res_247_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__1(v_x_236_, v___y_237_, v___y_238_, v___y_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_, v___y_245_);
lean_dec(v___y_245_);
lean_dec_ref(v___y_244_);
lean_dec(v___y_243_);
lean_dec_ref(v___y_242_);
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
lean_dec(v___y_239_);
lean_dec_ref(v___y_238_);
lean_dec(v___y_237_);
lean_dec_ref(v_x_236_);
return v_res_247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__2(lean_object* v_x_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_){
_start:
{
lean_object* v___x_260_; 
v___x_260_ = l_Lean_Meta_Sym_DSimp_beta___redArg(v___y_249_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_);
if (lean_ptr_tag(v___x_260_) == 0)
{
lean_object* v_a_261_; 
v_a_261_ = lean_ctor_get(v___x_260_, 0);
lean_inc(v_a_261_);
if (lean_obj_tag(v_a_261_) == 0)
{
uint8_t v_done_262_; 
v_done_262_ = lean_ctor_get_uint8(v_a_261_, 0);
lean_dec_ref_known(v_a_261_, 0);
if (v_done_262_ == 0)
{
lean_object* v___x_263_; 
lean_dec_ref_known(v___x_260_, 1);
v___x_263_ = l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteDsimproc___redArg(v___y_249_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_);
return v___x_263_;
}
else
{
lean_dec_ref(v___y_249_);
return v___x_260_;
}
}
else
{
uint8_t v_done_264_; 
lean_dec_ref(v___y_249_);
v_done_264_ = lean_ctor_get_uint8(v_a_261_, sizeof(void*)*1);
if (v_done_264_ == 0)
{
lean_object* v_e_x27_265_; lean_object* v___x_267_; uint8_t v_isShared_268_; uint8_t v_isSharedCheck_283_; 
lean_dec_ref_known(v___x_260_, 1);
v_e_x27_265_ = lean_ctor_get(v_a_261_, 0);
v_isSharedCheck_283_ = !lean_is_exclusive(v_a_261_);
if (v_isSharedCheck_283_ == 0)
{
v___x_267_ = v_a_261_;
v_isShared_268_ = v_isSharedCheck_283_;
goto v_resetjp_266_;
}
else
{
lean_inc(v_e_x27_265_);
lean_dec(v_a_261_);
v___x_267_ = lean_box(0);
v_isShared_268_ = v_isSharedCheck_283_;
goto v_resetjp_266_;
}
v_resetjp_266_:
{
lean_object* v___x_269_; 
lean_inc_ref(v_e_x27_265_);
v___x_269_ = l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteDsimproc___redArg(v_e_x27_265_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_);
if (lean_ptr_tag(v___x_269_) == 0)
{
lean_object* v_a_270_; 
v_a_270_ = lean_ctor_get(v___x_269_, 0);
if (lean_obj_tag(v_a_270_) == 0)
{
lean_object* v___x_272_; uint8_t v_isShared_273_; uint8_t v_isSharedCheck_281_; 
lean_inc_ref(v_a_270_);
v_isSharedCheck_281_ = !lean_is_exclusive(v___x_269_);
if (v_isSharedCheck_281_ == 0)
{
lean_object* v_unused_282_; 
v_unused_282_ = lean_ctor_get(v___x_269_, 0);
lean_dec(v_unused_282_);
v___x_272_ = v___x_269_;
v_isShared_273_ = v_isSharedCheck_281_;
goto v_resetjp_271_;
}
else
{
lean_dec(v___x_269_);
v___x_272_ = lean_box(0);
v_isShared_273_ = v_isSharedCheck_281_;
goto v_resetjp_271_;
}
v_resetjp_271_:
{
uint8_t v_done_274_; lean_object* v___x_276_; 
v_done_274_ = lean_ctor_get_uint8(v_a_270_, 0);
lean_dec_ref_known(v_a_270_, 0);
if (v_isShared_268_ == 0)
{
v___x_276_ = v___x_267_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_280_; 
v_reuseFailAlloc_280_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_280_, 0, v_e_x27_265_);
v___x_276_ = v_reuseFailAlloc_280_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
lean_object* v___x_278_; 
lean_ctor_set_uint8(v___x_276_, sizeof(void*)*1, v_done_274_);
if (v_isShared_273_ == 0)
{
lean_ctor_set(v___x_272_, 0, v___x_276_);
v___x_278_ = v___x_272_;
goto v_reusejp_277_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v___x_276_);
v___x_278_ = v_reuseFailAlloc_279_;
goto v_reusejp_277_;
}
v_reusejp_277_:
{
return v___x_278_;
}
}
}
}
else
{
lean_del_object(v___x_267_);
lean_dec_ref(v_e_x27_265_);
return v___x_269_;
}
}
else
{
lean_del_object(v___x_267_);
lean_dec_ref(v_e_x27_265_);
return v___x_269_;
}
}
}
else
{
lean_dec_ref_known(v_a_261_, 1);
return v___x_260_;
}
}
}
else
{
lean_dec_ref(v___y_249_);
return v___x_260_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__2___boxed(lean_object* v_x_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_){
_start:
{
lean_object* v_res_296_; 
v_res_296_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__2(v_x_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_, v___y_291_, v___y_292_, v___y_293_, v___y_294_);
lean_dec(v___y_294_);
lean_dec_ref(v___y_293_);
lean_dec(v___y_292_);
lean_dec_ref(v___y_291_);
lean_dec(v___y_290_);
lean_dec_ref(v___y_289_);
lean_dec(v___y_288_);
lean_dec_ref(v___y_287_);
lean_dec(v___y_286_);
return v_res_296_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__3(lean_object* v___f_297_, lean_object* v_x_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_){
_start:
{
lean_object* v___x_310_; lean_object* v___x_311_; 
v___x_310_ = lean_box(0);
v___x_311_ = l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg(v___y_299_, v___y_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_, v___y_308_);
if (lean_ptr_tag(v___x_311_) == 0)
{
lean_object* v_a_312_; 
v_a_312_ = lean_ctor_get(v___x_311_, 0);
lean_inc(v_a_312_);
if (lean_obj_tag(v_a_312_) == 0)
{
uint8_t v_done_313_; 
v_done_313_ = lean_ctor_get_uint8(v_a_312_, 0);
lean_dec_ref_known(v_a_312_, 0);
if (v_done_313_ == 0)
{
lean_object* v___x_314_; 
lean_dec_ref_known(v___x_311_, 1);
lean_inc(v___y_308_);
lean_inc_ref(v___y_307_);
lean_inc(v___y_306_);
lean_inc_ref(v___y_305_);
lean_inc(v___y_304_);
lean_inc_ref(v___y_303_);
lean_inc(v___y_302_);
lean_inc_ref(v___y_301_);
lean_inc(v___y_300_);
v___x_314_ = lean_apply_12(v___f_297_, v___x_310_, v___y_299_, v___y_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_, v___y_308_, lean_box(0));
return v___x_314_;
}
else
{
lean_dec_ref(v___y_299_);
lean_dec_ref(v___f_297_);
return v___x_311_;
}
}
else
{
uint8_t v_done_315_; 
lean_dec_ref(v___y_299_);
v_done_315_ = lean_ctor_get_uint8(v_a_312_, sizeof(void*)*1);
if (v_done_315_ == 0)
{
lean_object* v_e_x27_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_334_; 
lean_dec_ref_known(v___x_311_, 1);
v_e_x27_316_ = lean_ctor_get(v_a_312_, 0);
v_isSharedCheck_334_ = !lean_is_exclusive(v_a_312_);
if (v_isSharedCheck_334_ == 0)
{
v___x_318_ = v_a_312_;
v_isShared_319_ = v_isSharedCheck_334_;
goto v_resetjp_317_;
}
else
{
lean_inc(v_e_x27_316_);
lean_dec(v_a_312_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_334_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v___x_320_; 
lean_inc(v___y_308_);
lean_inc_ref(v___y_307_);
lean_inc(v___y_306_);
lean_inc_ref(v___y_305_);
lean_inc(v___y_304_);
lean_inc_ref(v___y_303_);
lean_inc(v___y_302_);
lean_inc_ref(v___y_301_);
lean_inc(v___y_300_);
lean_inc_ref(v_e_x27_316_);
v___x_320_ = lean_apply_12(v___f_297_, v___x_310_, v_e_x27_316_, v___y_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_, v___y_308_, lean_box(0));
if (lean_ptr_tag(v___x_320_) == 0)
{
lean_object* v_a_321_; 
v_a_321_ = lean_ctor_get(v___x_320_, 0);
lean_inc(v_a_321_);
if (lean_obj_tag(v_a_321_) == 0)
{
lean_object* v___x_323_; uint8_t v_isShared_324_; uint8_t v_isSharedCheck_332_; 
v_isSharedCheck_332_ = !lean_is_exclusive(v___x_320_);
if (v_isSharedCheck_332_ == 0)
{
lean_object* v_unused_333_; 
v_unused_333_ = lean_ctor_get(v___x_320_, 0);
lean_dec(v_unused_333_);
v___x_323_ = v___x_320_;
v_isShared_324_ = v_isSharedCheck_332_;
goto v_resetjp_322_;
}
else
{
lean_dec(v___x_320_);
v___x_323_ = lean_box(0);
v_isShared_324_ = v_isSharedCheck_332_;
goto v_resetjp_322_;
}
v_resetjp_322_:
{
uint8_t v_done_325_; lean_object* v___x_327_; 
v_done_325_ = lean_ctor_get_uint8(v_a_321_, 0);
lean_dec_ref_known(v_a_321_, 0);
if (v_isShared_319_ == 0)
{
v___x_327_ = v___x_318_;
goto v_reusejp_326_;
}
else
{
lean_object* v_reuseFailAlloc_331_; 
v_reuseFailAlloc_331_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_331_, 0, v_e_x27_316_);
v___x_327_ = v_reuseFailAlloc_331_;
goto v_reusejp_326_;
}
v_reusejp_326_:
{
lean_object* v___x_329_; 
lean_ctor_set_uint8(v___x_327_, sizeof(void*)*1, v_done_325_);
if (v_isShared_324_ == 0)
{
lean_ctor_set(v___x_323_, 0, v___x_327_);
v___x_329_ = v___x_323_;
goto v_reusejp_328_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v___x_327_);
v___x_329_ = v_reuseFailAlloc_330_;
goto v_reusejp_328_;
}
v_reusejp_328_:
{
return v___x_329_;
}
}
}
}
else
{
lean_dec_ref_known(v_a_321_, 1);
lean_del_object(v___x_318_);
lean_dec_ref(v_e_x27_316_);
return v___x_320_;
}
}
else
{
lean_del_object(v___x_318_);
lean_dec_ref(v_e_x27_316_);
return v___x_320_;
}
}
}
else
{
lean_dec_ref_known(v_a_312_, 1);
lean_dec_ref(v___f_297_);
return v___x_311_;
}
}
}
else
{
lean_dec_ref(v___y_299_);
lean_dec_ref(v___f_297_);
return v___x_311_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__3___boxed(lean_object* v___f_335_, lean_object* v_x_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_){
_start:
{
lean_object* v_res_348_; 
v_res_348_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__3(v___f_335_, v_x_336_, v___y_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_, v___y_343_, v___y_344_, v___y_345_, v___y_346_);
lean_dec(v___y_346_);
lean_dec_ref(v___y_345_);
lean_dec(v___y_344_);
lean_dec_ref(v___y_343_);
lean_dec(v___y_342_);
lean_dec_ref(v___y_341_);
lean_dec(v___y_340_);
lean_dec_ref(v___y_339_);
lean_dec(v___y_338_);
return v_res_348_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__4(lean_object* v___f_349_, lean_object* v_x_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_){
_start:
{
lean_object* v___x_362_; lean_object* v___x_363_; 
v___x_362_ = lean_box(0);
v___x_363_ = l_Lean_Meta_Sym_DSimp_zeta___redArg(v___y_351_, v___y_355_, v___y_356_, v___y_357_, v___y_358_, v___y_359_, v___y_360_);
if (lean_ptr_tag(v___x_363_) == 0)
{
lean_object* v_a_364_; 
v_a_364_ = lean_ctor_get(v___x_363_, 0);
lean_inc(v_a_364_);
if (lean_obj_tag(v_a_364_) == 0)
{
uint8_t v_done_365_; 
v_done_365_ = lean_ctor_get_uint8(v_a_364_, 0);
lean_dec_ref_known(v_a_364_, 0);
if (v_done_365_ == 0)
{
lean_object* v___x_366_; 
lean_dec_ref_known(v___x_363_, 1);
lean_inc(v___y_360_);
lean_inc_ref(v___y_359_);
lean_inc(v___y_358_);
lean_inc_ref(v___y_357_);
lean_inc(v___y_356_);
lean_inc_ref(v___y_355_);
lean_inc(v___y_354_);
lean_inc_ref(v___y_353_);
lean_inc(v___y_352_);
v___x_366_ = lean_apply_12(v___f_349_, v___x_362_, v___y_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_, v___y_356_, v___y_357_, v___y_358_, v___y_359_, v___y_360_, lean_box(0));
return v___x_366_;
}
else
{
lean_dec_ref(v___y_351_);
lean_dec_ref(v___f_349_);
return v___x_363_;
}
}
else
{
uint8_t v_done_367_; 
lean_dec_ref(v___y_351_);
v_done_367_ = lean_ctor_get_uint8(v_a_364_, sizeof(void*)*1);
if (v_done_367_ == 0)
{
lean_object* v_e_x27_368_; lean_object* v___x_370_; uint8_t v_isShared_371_; uint8_t v_isSharedCheck_386_; 
lean_dec_ref_known(v___x_363_, 1);
v_e_x27_368_ = lean_ctor_get(v_a_364_, 0);
v_isSharedCheck_386_ = !lean_is_exclusive(v_a_364_);
if (v_isSharedCheck_386_ == 0)
{
v___x_370_ = v_a_364_;
v_isShared_371_ = v_isSharedCheck_386_;
goto v_resetjp_369_;
}
else
{
lean_inc(v_e_x27_368_);
lean_dec(v_a_364_);
v___x_370_ = lean_box(0);
v_isShared_371_ = v_isSharedCheck_386_;
goto v_resetjp_369_;
}
v_resetjp_369_:
{
lean_object* v___x_372_; 
lean_inc(v___y_360_);
lean_inc_ref(v___y_359_);
lean_inc(v___y_358_);
lean_inc_ref(v___y_357_);
lean_inc(v___y_356_);
lean_inc_ref(v___y_355_);
lean_inc(v___y_354_);
lean_inc_ref(v___y_353_);
lean_inc(v___y_352_);
lean_inc_ref(v_e_x27_368_);
v___x_372_ = lean_apply_12(v___f_349_, v___x_362_, v_e_x27_368_, v___y_352_, v___y_353_, v___y_354_, v___y_355_, v___y_356_, v___y_357_, v___y_358_, v___y_359_, v___y_360_, lean_box(0));
if (lean_ptr_tag(v___x_372_) == 0)
{
lean_object* v_a_373_; 
v_a_373_ = lean_ctor_get(v___x_372_, 0);
lean_inc(v_a_373_);
if (lean_obj_tag(v_a_373_) == 0)
{
lean_object* v___x_375_; uint8_t v_isShared_376_; uint8_t v_isSharedCheck_384_; 
v_isSharedCheck_384_ = !lean_is_exclusive(v___x_372_);
if (v_isSharedCheck_384_ == 0)
{
lean_object* v_unused_385_; 
v_unused_385_ = lean_ctor_get(v___x_372_, 0);
lean_dec(v_unused_385_);
v___x_375_ = v___x_372_;
v_isShared_376_ = v_isSharedCheck_384_;
goto v_resetjp_374_;
}
else
{
lean_dec(v___x_372_);
v___x_375_ = lean_box(0);
v_isShared_376_ = v_isSharedCheck_384_;
goto v_resetjp_374_;
}
v_resetjp_374_:
{
uint8_t v_done_377_; lean_object* v___x_379_; 
v_done_377_ = lean_ctor_get_uint8(v_a_373_, 0);
lean_dec_ref_known(v_a_373_, 0);
if (v_isShared_371_ == 0)
{
v___x_379_ = v___x_370_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v_e_x27_368_);
v___x_379_ = v_reuseFailAlloc_383_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
lean_object* v___x_381_; 
lean_ctor_set_uint8(v___x_379_, sizeof(void*)*1, v_done_377_);
if (v_isShared_376_ == 0)
{
lean_ctor_set(v___x_375_, 0, v___x_379_);
v___x_381_ = v___x_375_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v___x_379_);
v___x_381_ = v_reuseFailAlloc_382_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
return v___x_381_;
}
}
}
}
else
{
lean_dec_ref_known(v_a_373_, 1);
lean_del_object(v___x_370_);
lean_dec_ref(v_e_x27_368_);
return v___x_372_;
}
}
else
{
lean_del_object(v___x_370_);
lean_dec_ref(v_e_x27_368_);
return v___x_372_;
}
}
}
else
{
lean_dec_ref_known(v_a_364_, 1);
lean_dec_ref(v___f_349_);
return v___x_363_;
}
}
}
else
{
lean_dec_ref(v___y_351_);
lean_dec_ref(v___f_349_);
return v___x_363_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__4___boxed(lean_object* v___f_387_, lean_object* v_x_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_){
_start:
{
lean_object* v_res_400_; 
v_res_400_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__4(v___f_387_, v_x_388_, v___y_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_, v___y_395_, v___y_396_, v___y_397_, v___y_398_);
lean_dec(v___y_398_);
lean_dec_ref(v___y_397_);
lean_dec(v___y_396_);
lean_dec_ref(v___y_395_);
lean_dec(v___y_394_);
lean_dec_ref(v___y_393_);
lean_dec(v___y_392_);
lean_dec_ref(v___y_391_);
lean_dec(v___y_390_);
return v_res_400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5(uint8_t v___x_412_, lean_object* v_e_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_){
_start:
{
lean_object* v___x_424_; lean_object* v___x_425_; uint8_t v___x_426_; 
v___x_424_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___closed__5));
v___x_425_ = lean_unsigned_to_nat(1u);
v___x_426_ = l_Lean_Expr_isAppOfArity(v_e_413_, v___x_424_, v___x_425_);
if (v___x_426_ == 0)
{
lean_object* v___x_427_; 
v___x_427_ = l_Lean_Meta_Sym_Simp_simpControl(v_e_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_);
if (lean_ptr_tag(v___x_427_) == 0)
{
lean_object* v_a_428_; lean_object* v___x_430_; uint8_t v_isShared_431_; uint8_t v_isSharedCheck_456_; 
v_a_428_ = lean_ctor_get(v___x_427_, 0);
v_isSharedCheck_456_ = !lean_is_exclusive(v___x_427_);
if (v_isSharedCheck_456_ == 0)
{
v___x_430_ = v___x_427_;
v_isShared_431_ = v_isSharedCheck_456_;
goto v_resetjp_429_;
}
else
{
lean_inc(v_a_428_);
lean_dec(v___x_427_);
v___x_430_ = lean_box(0);
v_isShared_431_ = v_isSharedCheck_456_;
goto v_resetjp_429_;
}
v_resetjp_429_:
{
if (lean_obj_tag(v_a_428_) == 0)
{
uint8_t v_contextDependent_432_; lean_object* v___x_434_; uint8_t v_isShared_435_; uint8_t v_isSharedCheck_442_; 
v_contextDependent_432_ = lean_ctor_get_uint8(v_a_428_, 1);
v_isSharedCheck_442_ = !lean_is_exclusive(v_a_428_);
if (v_isSharedCheck_442_ == 0)
{
v___x_434_ = v_a_428_;
v_isShared_435_ = v_isSharedCheck_442_;
goto v_resetjp_433_;
}
else
{
lean_dec(v_a_428_);
v___x_434_ = lean_box(0);
v_isShared_435_ = v_isSharedCheck_442_;
goto v_resetjp_433_;
}
v_resetjp_433_:
{
lean_object* v___x_437_; 
if (v_isShared_435_ == 0)
{
v___x_437_ = v___x_434_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v_reuseFailAlloc_441_, 1, v_contextDependent_432_);
v___x_437_ = v_reuseFailAlloc_441_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
lean_object* v___x_439_; 
lean_ctor_set_uint8(v___x_437_, 0, v___x_426_);
if (v_isShared_431_ == 0)
{
lean_ctor_set(v___x_430_, 0, v___x_437_);
v___x_439_ = v___x_430_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_440_; 
v_reuseFailAlloc_440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_440_, 0, v___x_437_);
v___x_439_ = v_reuseFailAlloc_440_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
return v___x_439_;
}
}
}
}
else
{
lean_object* v_e_x27_443_; lean_object* v_proof_444_; uint8_t v_contextDependent_445_; lean_object* v___x_447_; uint8_t v_isShared_448_; uint8_t v_isSharedCheck_455_; 
v_e_x27_443_ = lean_ctor_get(v_a_428_, 0);
v_proof_444_ = lean_ctor_get(v_a_428_, 1);
v_contextDependent_445_ = lean_ctor_get_uint8(v_a_428_, sizeof(void*)*2 + 1);
v_isSharedCheck_455_ = !lean_is_exclusive(v_a_428_);
if (v_isSharedCheck_455_ == 0)
{
v___x_447_ = v_a_428_;
v_isShared_448_ = v_isSharedCheck_455_;
goto v_resetjp_446_;
}
else
{
lean_inc(v_proof_444_);
lean_inc(v_e_x27_443_);
lean_dec(v_a_428_);
v___x_447_ = lean_box(0);
v_isShared_448_ = v_isSharedCheck_455_;
goto v_resetjp_446_;
}
v_resetjp_446_:
{
lean_object* v___x_450_; 
if (v_isShared_448_ == 0)
{
v___x_450_ = v___x_447_;
goto v_reusejp_449_;
}
else
{
lean_object* v_reuseFailAlloc_454_; 
v_reuseFailAlloc_454_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_454_, 0, v_e_x27_443_);
lean_ctor_set(v_reuseFailAlloc_454_, 1, v_proof_444_);
lean_ctor_set_uint8(v_reuseFailAlloc_454_, sizeof(void*)*2 + 1, v_contextDependent_445_);
v___x_450_ = v_reuseFailAlloc_454_;
goto v_reusejp_449_;
}
v_reusejp_449_:
{
lean_object* v___x_452_; 
lean_ctor_set_uint8(v___x_450_, sizeof(void*)*2, v___x_426_);
if (v_isShared_431_ == 0)
{
lean_ctor_set(v___x_430_, 0, v___x_450_);
v___x_452_ = v___x_430_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v___x_450_);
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
else
{
return v___x_427_;
}
}
else
{
uint8_t v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
lean_dec_ref(v_e_413_);
v___x_457_ = 0;
v___x_458_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_458_, 0, v___x_412_);
lean_ctor_set_uint8(v___x_458_, 1, v___x_457_);
v___x_459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_459_, 0, v___x_458_);
return v___x_459_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5___boxed(lean_object* v___x_460_, lean_object* v_e_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_){
_start:
{
uint8_t v___x_167097__boxed_472_; lean_object* v_res_473_; 
v___x_167097__boxed_472_ = lean_unbox(v___x_460_);
v_res_473_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__5(v___x_167097__boxed_472_, v_e_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_, v___y_470_);
lean_dec(v___y_470_);
lean_dec_ref(v___y_469_);
lean_dec(v___y_468_);
lean_dec_ref(v___y_467_);
lean_dec(v___y_466_);
lean_dec_ref(v___y_465_);
lean_dec(v___y_464_);
lean_dec_ref(v___y_463_);
lean_dec(v___y_462_);
return v_res_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6(lean_object* v_val_474_, lean_object* v_a_475_, lean_object* v___x_476_, lean_object* v_x_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_){
_start:
{
lean_object* v___x_489_; 
lean_inc_ref(v___y_478_);
v___x_489_ = l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteSimproc(v_val_474_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_);
if (lean_ptr_tag(v___x_489_) == 0)
{
lean_object* v_a_490_; 
v_a_490_ = lean_ctor_get(v___x_489_, 0);
lean_inc(v_a_490_);
if (lean_obj_tag(v_a_490_) == 0)
{
uint8_t v_done_491_; 
v_done_491_ = lean_ctor_get_uint8(v_a_490_, 0);
if (v_done_491_ == 0)
{
uint8_t v_contextDependent_492_; lean_object* v___x_493_; 
lean_dec_ref_known(v___x_489_, 1);
v_contextDependent_492_ = lean_ctor_get_uint8(v_a_490_, 1);
lean_dec_ref_known(v_a_490_, 0);
v___x_493_ = l_Lean_Meta_Sym_Simp_Theorems_rewrite(v_a_475_, v___x_476_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_);
if (lean_ptr_tag(v___x_493_) == 0)
{
lean_object* v_a_494_; uint8_t v___y_496_; 
v_a_494_ = lean_ctor_get(v___x_493_, 0);
if (v_contextDependent_492_ == 0)
{
return v___x_493_;
}
else
{
if (lean_obj_tag(v_a_494_) == 0)
{
uint8_t v_contextDependent_506_; 
v_contextDependent_506_ = lean_ctor_get_uint8(v_a_494_, 1);
v___y_496_ = v_contextDependent_506_;
goto v___jp_495_;
}
else
{
uint8_t v_contextDependent_507_; 
v_contextDependent_507_ = lean_ctor_get_uint8(v_a_494_, sizeof(void*)*2 + 1);
v___y_496_ = v_contextDependent_507_;
goto v___jp_495_;
}
}
v___jp_495_:
{
if (v___y_496_ == 0)
{
lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_504_; 
lean_inc(v_a_494_);
v_isSharedCheck_504_ = !lean_is_exclusive(v___x_493_);
if (v_isSharedCheck_504_ == 0)
{
lean_object* v_unused_505_; 
v_unused_505_ = lean_ctor_get(v___x_493_, 0);
lean_dec(v_unused_505_);
v___x_498_ = v___x_493_;
v_isShared_499_ = v_isSharedCheck_504_;
goto v_resetjp_497_;
}
else
{
lean_dec(v___x_493_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_504_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
lean_object* v___x_500_; lean_object* v___x_502_; 
v___x_500_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_494_);
if (v_isShared_499_ == 0)
{
lean_ctor_set(v___x_498_, 0, v___x_500_);
v___x_502_ = v___x_498_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v___x_500_);
v___x_502_ = v_reuseFailAlloc_503_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
return v___x_502_;
}
}
}
else
{
return v___x_493_;
}
}
}
else
{
return v___x_493_;
}
}
else
{
lean_dec_ref_known(v_a_490_, 0);
lean_dec_ref(v___y_478_);
lean_dec_ref(v___x_476_);
return v___x_489_;
}
}
else
{
uint8_t v_done_508_; 
v_done_508_ = lean_ctor_get_uint8(v_a_490_, sizeof(void*)*2);
if (v_done_508_ == 0)
{
lean_object* v_e_x27_509_; lean_object* v_proof_510_; uint8_t v_contextDependent_511_; lean_object* v___x_513_; uint8_t v_isShared_514_; uint8_t v_isSharedCheck_561_; 
lean_dec_ref_known(v___x_489_, 1);
v_e_x27_509_ = lean_ctor_get(v_a_490_, 0);
v_proof_510_ = lean_ctor_get(v_a_490_, 1);
v_contextDependent_511_ = lean_ctor_get_uint8(v_a_490_, sizeof(void*)*2 + 1);
v_isSharedCheck_561_ = !lean_is_exclusive(v_a_490_);
if (v_isSharedCheck_561_ == 0)
{
v___x_513_ = v_a_490_;
v_isShared_514_ = v_isSharedCheck_561_;
goto v_resetjp_512_;
}
else
{
lean_inc(v_proof_510_);
lean_inc(v_e_x27_509_);
lean_dec(v_a_490_);
v___x_513_ = lean_box(0);
v_isShared_514_ = v_isSharedCheck_561_;
goto v_resetjp_512_;
}
v_resetjp_512_:
{
lean_object* v___x_515_; 
lean_inc_ref(v_e_x27_509_);
v___x_515_ = l_Lean_Meta_Sym_Simp_Theorems_rewrite(v_a_475_, v___x_476_, v_e_x27_509_, v___y_479_, v___y_480_, v___y_481_, v___y_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_);
if (lean_ptr_tag(v___x_515_) == 0)
{
lean_object* v_a_516_; lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_560_; 
v_a_516_ = lean_ctor_get(v___x_515_, 0);
v_isSharedCheck_560_ = !lean_is_exclusive(v___x_515_);
if (v_isSharedCheck_560_ == 0)
{
v___x_518_ = v___x_515_;
v_isShared_519_ = v_isSharedCheck_560_;
goto v_resetjp_517_;
}
else
{
lean_inc(v_a_516_);
lean_dec(v___x_515_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_560_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
if (lean_obj_tag(v_a_516_) == 0)
{
uint8_t v_done_520_; uint8_t v_contextDependent_521_; uint8_t v___y_523_; 
lean_dec_ref(v___y_478_);
v_done_520_ = lean_ctor_get_uint8(v_a_516_, 0);
v_contextDependent_521_ = lean_ctor_get_uint8(v_a_516_, 1);
lean_dec_ref_known(v_a_516_, 0);
if (v_contextDependent_511_ == 0)
{
v___y_523_ = v_contextDependent_521_;
goto v___jp_522_;
}
else
{
v___y_523_ = v_contextDependent_511_;
goto v___jp_522_;
}
v___jp_522_:
{
lean_object* v___x_525_; 
if (v_isShared_514_ == 0)
{
v___x_525_ = v___x_513_;
goto v_reusejp_524_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v_e_x27_509_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v_proof_510_);
v___x_525_ = v_reuseFailAlloc_529_;
goto v_reusejp_524_;
}
v_reusejp_524_:
{
lean_object* v___x_527_; 
lean_ctor_set_uint8(v___x_525_, sizeof(void*)*2, v_done_520_);
lean_ctor_set_uint8(v___x_525_, sizeof(void*)*2 + 1, v___y_523_);
if (v_isShared_519_ == 0)
{
lean_ctor_set(v___x_518_, 0, v___x_525_);
v___x_527_ = v___x_518_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v___x_525_);
v___x_527_ = v_reuseFailAlloc_528_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
return v___x_527_;
}
}
}
}
else
{
lean_object* v_e_x27_530_; lean_object* v_proof_531_; uint8_t v_done_532_; uint8_t v_contextDependent_533_; lean_object* v___x_535_; uint8_t v_isShared_536_; uint8_t v_isSharedCheck_559_; 
lean_del_object(v___x_518_);
lean_del_object(v___x_513_);
v_e_x27_530_ = lean_ctor_get(v_a_516_, 0);
v_proof_531_ = lean_ctor_get(v_a_516_, 1);
v_done_532_ = lean_ctor_get_uint8(v_a_516_, sizeof(void*)*2);
v_contextDependent_533_ = lean_ctor_get_uint8(v_a_516_, sizeof(void*)*2 + 1);
v_isSharedCheck_559_ = !lean_is_exclusive(v_a_516_);
if (v_isSharedCheck_559_ == 0)
{
v___x_535_ = v_a_516_;
v_isShared_536_ = v_isSharedCheck_559_;
goto v_resetjp_534_;
}
else
{
lean_inc(v_proof_531_);
lean_inc(v_e_x27_530_);
lean_dec(v_a_516_);
v___x_535_ = lean_box(0);
v_isShared_536_ = v_isSharedCheck_559_;
goto v_resetjp_534_;
}
v_resetjp_534_:
{
lean_object* v___x_537_; 
lean_inc_ref(v_e_x27_530_);
v___x_537_ = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_478_, v_e_x27_509_, v_proof_510_, v_e_x27_530_, v_proof_531_, v___y_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_);
if (lean_ptr_tag(v___x_537_) == 0)
{
lean_object* v_a_538_; lean_object* v___x_540_; uint8_t v_isShared_541_; uint8_t v_isSharedCheck_550_; 
v_a_538_ = lean_ctor_get(v___x_537_, 0);
v_isSharedCheck_550_ = !lean_is_exclusive(v___x_537_);
if (v_isSharedCheck_550_ == 0)
{
v___x_540_ = v___x_537_;
v_isShared_541_ = v_isSharedCheck_550_;
goto v_resetjp_539_;
}
else
{
lean_inc(v_a_538_);
lean_dec(v___x_537_);
v___x_540_ = lean_box(0);
v_isShared_541_ = v_isSharedCheck_550_;
goto v_resetjp_539_;
}
v_resetjp_539_:
{
uint8_t v___y_543_; 
if (v_contextDependent_511_ == 0)
{
v___y_543_ = v_contextDependent_533_;
goto v___jp_542_;
}
else
{
v___y_543_ = v_contextDependent_511_;
goto v___jp_542_;
}
v___jp_542_:
{
lean_object* v___x_545_; 
if (v_isShared_536_ == 0)
{
lean_ctor_set(v___x_535_, 1, v_a_538_);
v___x_545_ = v___x_535_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v_e_x27_530_);
lean_ctor_set(v_reuseFailAlloc_549_, 1, v_a_538_);
lean_ctor_set_uint8(v_reuseFailAlloc_549_, sizeof(void*)*2, v_done_532_);
v___x_545_ = v_reuseFailAlloc_549_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
lean_object* v___x_547_; 
lean_ctor_set_uint8(v___x_545_, sizeof(void*)*2 + 1, v___y_543_);
if (v_isShared_541_ == 0)
{
lean_ctor_set(v___x_540_, 0, v___x_545_);
v___x_547_ = v___x_540_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v___x_545_);
v___x_547_ = v_reuseFailAlloc_548_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
return v___x_547_;
}
}
}
}
}
else
{
lean_object* v_a_551_; lean_object* v___x_553_; uint8_t v_isShared_554_; uint8_t v_isSharedCheck_558_; 
lean_del_object(v___x_535_);
lean_dec_ref(v_e_x27_530_);
v_a_551_ = lean_ctor_get(v___x_537_, 0);
v_isSharedCheck_558_ = !lean_is_exclusive(v___x_537_);
if (v_isSharedCheck_558_ == 0)
{
v___x_553_ = v___x_537_;
v_isShared_554_ = v_isSharedCheck_558_;
goto v_resetjp_552_;
}
else
{
lean_inc(v_a_551_);
lean_dec(v___x_537_);
v___x_553_ = lean_box(0);
v_isShared_554_ = v_isSharedCheck_558_;
goto v_resetjp_552_;
}
v_resetjp_552_:
{
lean_object* v___x_556_; 
if (v_isShared_554_ == 0)
{
v___x_556_ = v___x_553_;
goto v_reusejp_555_;
}
else
{
lean_object* v_reuseFailAlloc_557_; 
v_reuseFailAlloc_557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_557_, 0, v_a_551_);
v___x_556_ = v_reuseFailAlloc_557_;
goto v_reusejp_555_;
}
v_reusejp_555_:
{
return v___x_556_;
}
}
}
}
}
}
}
else
{
lean_del_object(v___x_513_);
lean_dec_ref(v_proof_510_);
lean_dec_ref(v_e_x27_509_);
lean_dec_ref(v___y_478_);
return v___x_515_;
}
}
}
else
{
lean_dec_ref_known(v_a_490_, 2);
lean_dec_ref(v___y_478_);
lean_dec_ref(v___x_476_);
return v___x_489_;
}
}
}
else
{
lean_dec_ref(v___y_478_);
lean_dec_ref(v___x_476_);
return v___x_489_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___boxed(lean_object* v_val_562_, lean_object* v_a_563_, lean_object* v___x_564_, lean_object* v_x_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_){
_start:
{
lean_object* v_res_577_; 
v_res_577_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6(v_val_562_, v_a_563_, v___x_564_, v_x_565_, v___y_566_, v___y_567_, v___y_568_, v___y_569_, v___y_570_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_);
lean_dec(v___y_575_);
lean_dec_ref(v___y_574_);
lean_dec(v___y_573_);
lean_dec_ref(v___y_572_);
lean_dec(v___y_571_);
lean_dec_ref(v___y_570_);
lean_dec(v___y_569_);
lean_dec_ref(v___y_568_);
lean_dec(v___y_567_);
lean_dec_ref(v_a_563_);
lean_dec(v_val_562_);
return v_res_577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__7(lean_object* v___x_578_, lean_object* v___f_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_){
_start:
{
lean_object* v___x_591_; lean_object* v___x_592_; 
v___x_591_ = lean_box(0);
v___x_592_ = l___private_Lean_Meta_Sym_Simp_EvalGround_0__Lean_Meta_Sym_Simp_evalGroundCore___redArg(v___y_580_, v___x_578_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
if (lean_ptr_tag(v___x_592_) == 0)
{
lean_object* v_a_593_; 
v_a_593_ = lean_ctor_get(v___x_592_, 0);
lean_inc(v_a_593_);
if (lean_obj_tag(v_a_593_) == 0)
{
uint8_t v_done_594_; 
v_done_594_ = lean_ctor_get_uint8(v_a_593_, 0);
if (v_done_594_ == 0)
{
uint8_t v_contextDependent_595_; lean_object* v___x_596_; 
lean_dec_ref_known(v___x_592_, 1);
v_contextDependent_595_ = lean_ctor_get_uint8(v_a_593_, 1);
lean_dec_ref_known(v_a_593_, 0);
v___x_596_ = lean_apply_12(v___f_579_, v___x_591_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, lean_box(0));
if (lean_ptr_tag(v___x_596_) == 0)
{
lean_object* v_a_597_; uint8_t v___y_599_; 
v_a_597_ = lean_ctor_get(v___x_596_, 0);
lean_inc(v_a_597_);
if (v_contextDependent_595_ == 0)
{
lean_dec(v_a_597_);
return v___x_596_;
}
else
{
if (lean_obj_tag(v_a_597_) == 0)
{
uint8_t v_contextDependent_609_; 
v_contextDependent_609_ = lean_ctor_get_uint8(v_a_597_, 1);
v___y_599_ = v_contextDependent_609_;
goto v___jp_598_;
}
else
{
uint8_t v_contextDependent_610_; 
v_contextDependent_610_ = lean_ctor_get_uint8(v_a_597_, sizeof(void*)*2 + 1);
v___y_599_ = v_contextDependent_610_;
goto v___jp_598_;
}
}
v___jp_598_:
{
if (v___y_599_ == 0)
{
lean_object* v___x_601_; uint8_t v_isShared_602_; uint8_t v_isSharedCheck_607_; 
v_isSharedCheck_607_ = !lean_is_exclusive(v___x_596_);
if (v_isSharedCheck_607_ == 0)
{
lean_object* v_unused_608_; 
v_unused_608_ = lean_ctor_get(v___x_596_, 0);
lean_dec(v_unused_608_);
v___x_601_ = v___x_596_;
v_isShared_602_ = v_isSharedCheck_607_;
goto v_resetjp_600_;
}
else
{
lean_dec(v___x_596_);
v___x_601_ = lean_box(0);
v_isShared_602_ = v_isSharedCheck_607_;
goto v_resetjp_600_;
}
v_resetjp_600_:
{
lean_object* v___x_603_; lean_object* v___x_605_; 
v___x_603_ = l_Lean_Meta_Sym_Simp_Result_withContextDependent(v_a_597_);
if (v_isShared_602_ == 0)
{
lean_ctor_set(v___x_601_, 0, v___x_603_);
v___x_605_ = v___x_601_;
goto v_reusejp_604_;
}
else
{
lean_object* v_reuseFailAlloc_606_; 
v_reuseFailAlloc_606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_606_, 0, v___x_603_);
v___x_605_ = v_reuseFailAlloc_606_;
goto v_reusejp_604_;
}
v_reusejp_604_:
{
return v___x_605_;
}
}
}
else
{
lean_dec(v_a_597_);
return v___x_596_;
}
}
}
else
{
return v___x_596_;
}
}
else
{
lean_dec_ref_known(v_a_593_, 0);
lean_dec(v___y_589_);
lean_dec_ref(v___y_588_);
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
lean_dec(v___y_583_);
lean_dec_ref(v___y_582_);
lean_dec(v___y_581_);
lean_dec_ref(v___y_580_);
lean_dec_ref(v___f_579_);
return v___x_592_;
}
}
else
{
uint8_t v_done_611_; 
v_done_611_ = lean_ctor_get_uint8(v_a_593_, sizeof(void*)*2);
if (v_done_611_ == 0)
{
lean_object* v_e_x27_612_; lean_object* v_proof_613_; uint8_t v_contextDependent_614_; lean_object* v___x_616_; uint8_t v_isShared_617_; uint8_t v_isSharedCheck_664_; 
lean_dec_ref_known(v___x_592_, 1);
v_e_x27_612_ = lean_ctor_get(v_a_593_, 0);
v_proof_613_ = lean_ctor_get(v_a_593_, 1);
v_contextDependent_614_ = lean_ctor_get_uint8(v_a_593_, sizeof(void*)*2 + 1);
v_isSharedCheck_664_ = !lean_is_exclusive(v_a_593_);
if (v_isSharedCheck_664_ == 0)
{
v___x_616_ = v_a_593_;
v_isShared_617_ = v_isSharedCheck_664_;
goto v_resetjp_615_;
}
else
{
lean_inc(v_proof_613_);
lean_inc(v_e_x27_612_);
lean_dec(v_a_593_);
v___x_616_ = lean_box(0);
v_isShared_617_ = v_isSharedCheck_664_;
goto v_resetjp_615_;
}
v_resetjp_615_:
{
lean_object* v___x_618_; 
lean_inc(v___y_589_);
lean_inc_ref(v___y_588_);
lean_inc(v___y_587_);
lean_inc_ref(v___y_586_);
lean_inc(v___y_585_);
lean_inc_ref(v___y_584_);
lean_inc_ref(v_e_x27_612_);
v___x_618_ = lean_apply_12(v___f_579_, v___x_591_, v_e_x27_612_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, lean_box(0));
if (lean_ptr_tag(v___x_618_) == 0)
{
lean_object* v_a_619_; lean_object* v___x_621_; uint8_t v_isShared_622_; uint8_t v_isSharedCheck_663_; 
v_a_619_ = lean_ctor_get(v___x_618_, 0);
v_isSharedCheck_663_ = !lean_is_exclusive(v___x_618_);
if (v_isSharedCheck_663_ == 0)
{
v___x_621_ = v___x_618_;
v_isShared_622_ = v_isSharedCheck_663_;
goto v_resetjp_620_;
}
else
{
lean_inc(v_a_619_);
lean_dec(v___x_618_);
v___x_621_ = lean_box(0);
v_isShared_622_ = v_isSharedCheck_663_;
goto v_resetjp_620_;
}
v_resetjp_620_:
{
if (lean_obj_tag(v_a_619_) == 0)
{
uint8_t v_done_623_; uint8_t v_contextDependent_624_; uint8_t v___y_626_; 
lean_dec(v___y_589_);
lean_dec_ref(v___y_588_);
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
lean_dec_ref(v___y_580_);
v_done_623_ = lean_ctor_get_uint8(v_a_619_, 0);
v_contextDependent_624_ = lean_ctor_get_uint8(v_a_619_, 1);
lean_dec_ref_known(v_a_619_, 0);
if (v_contextDependent_614_ == 0)
{
v___y_626_ = v_contextDependent_624_;
goto v___jp_625_;
}
else
{
v___y_626_ = v_contextDependent_614_;
goto v___jp_625_;
}
v___jp_625_:
{
lean_object* v___x_628_; 
if (v_isShared_617_ == 0)
{
v___x_628_ = v___x_616_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v_e_x27_612_);
lean_ctor_set(v_reuseFailAlloc_632_, 1, v_proof_613_);
v___x_628_ = v_reuseFailAlloc_632_;
goto v_reusejp_627_;
}
v_reusejp_627_:
{
lean_object* v___x_630_; 
lean_ctor_set_uint8(v___x_628_, sizeof(void*)*2, v_done_623_);
lean_ctor_set_uint8(v___x_628_, sizeof(void*)*2 + 1, v___y_626_);
if (v_isShared_622_ == 0)
{
lean_ctor_set(v___x_621_, 0, v___x_628_);
v___x_630_ = v___x_621_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_631_; 
v_reuseFailAlloc_631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_631_, 0, v___x_628_);
v___x_630_ = v_reuseFailAlloc_631_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
return v___x_630_;
}
}
}
}
else
{
lean_object* v_e_x27_633_; lean_object* v_proof_634_; uint8_t v_done_635_; uint8_t v_contextDependent_636_; lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_662_; 
lean_del_object(v___x_621_);
lean_del_object(v___x_616_);
v_e_x27_633_ = lean_ctor_get(v_a_619_, 0);
v_proof_634_ = lean_ctor_get(v_a_619_, 1);
v_done_635_ = lean_ctor_get_uint8(v_a_619_, sizeof(void*)*2);
v_contextDependent_636_ = lean_ctor_get_uint8(v_a_619_, sizeof(void*)*2 + 1);
v_isSharedCheck_662_ = !lean_is_exclusive(v_a_619_);
if (v_isSharedCheck_662_ == 0)
{
v___x_638_ = v_a_619_;
v_isShared_639_ = v_isSharedCheck_662_;
goto v_resetjp_637_;
}
else
{
lean_inc(v_proof_634_);
lean_inc(v_e_x27_633_);
lean_dec(v_a_619_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_662_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
lean_object* v___x_640_; 
lean_inc_ref(v_e_x27_633_);
v___x_640_ = l_Lean_Meta_Sym_Simp_mkEqTrans(v___y_580_, v_e_x27_612_, v_proof_613_, v_e_x27_633_, v_proof_634_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
lean_dec(v___y_589_);
lean_dec_ref(v___y_588_);
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
if (lean_ptr_tag(v___x_640_) == 0)
{
lean_object* v_a_641_; lean_object* v___x_643_; uint8_t v_isShared_644_; uint8_t v_isSharedCheck_653_; 
v_a_641_ = lean_ctor_get(v___x_640_, 0);
v_isSharedCheck_653_ = !lean_is_exclusive(v___x_640_);
if (v_isSharedCheck_653_ == 0)
{
v___x_643_ = v___x_640_;
v_isShared_644_ = v_isSharedCheck_653_;
goto v_resetjp_642_;
}
else
{
lean_inc(v_a_641_);
lean_dec(v___x_640_);
v___x_643_ = lean_box(0);
v_isShared_644_ = v_isSharedCheck_653_;
goto v_resetjp_642_;
}
v_resetjp_642_:
{
uint8_t v___y_646_; 
if (v_contextDependent_614_ == 0)
{
v___y_646_ = v_contextDependent_636_;
goto v___jp_645_;
}
else
{
v___y_646_ = v_contextDependent_614_;
goto v___jp_645_;
}
v___jp_645_:
{
lean_object* v___x_648_; 
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 1, v_a_641_);
v___x_648_ = v___x_638_;
goto v_reusejp_647_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v_e_x27_633_);
lean_ctor_set(v_reuseFailAlloc_652_, 1, v_a_641_);
lean_ctor_set_uint8(v_reuseFailAlloc_652_, sizeof(void*)*2, v_done_635_);
v___x_648_ = v_reuseFailAlloc_652_;
goto v_reusejp_647_;
}
v_reusejp_647_:
{
lean_object* v___x_650_; 
lean_ctor_set_uint8(v___x_648_, sizeof(void*)*2 + 1, v___y_646_);
if (v_isShared_644_ == 0)
{
lean_ctor_set(v___x_643_, 0, v___x_648_);
v___x_650_ = v___x_643_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v___x_648_);
v___x_650_ = v_reuseFailAlloc_651_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
return v___x_650_;
}
}
}
}
}
else
{
lean_object* v_a_654_; lean_object* v___x_656_; uint8_t v_isShared_657_; uint8_t v_isSharedCheck_661_; 
lean_del_object(v___x_638_);
lean_dec_ref(v_e_x27_633_);
v_a_654_ = lean_ctor_get(v___x_640_, 0);
v_isSharedCheck_661_ = !lean_is_exclusive(v___x_640_);
if (v_isSharedCheck_661_ == 0)
{
v___x_656_ = v___x_640_;
v_isShared_657_ = v_isSharedCheck_661_;
goto v_resetjp_655_;
}
else
{
lean_inc(v_a_654_);
lean_dec(v___x_640_);
v___x_656_ = lean_box(0);
v_isShared_657_ = v_isSharedCheck_661_;
goto v_resetjp_655_;
}
v_resetjp_655_:
{
lean_object* v___x_659_; 
if (v_isShared_657_ == 0)
{
v___x_659_ = v___x_656_;
goto v_reusejp_658_;
}
else
{
lean_object* v_reuseFailAlloc_660_; 
v_reuseFailAlloc_660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_660_, 0, v_a_654_);
v___x_659_ = v_reuseFailAlloc_660_;
goto v_reusejp_658_;
}
v_reusejp_658_:
{
return v___x_659_;
}
}
}
}
}
}
}
else
{
lean_del_object(v___x_616_);
lean_dec_ref(v_proof_613_);
lean_dec_ref(v_e_x27_612_);
lean_dec(v___y_589_);
lean_dec_ref(v___y_588_);
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
lean_dec_ref(v___y_580_);
return v___x_618_;
}
}
}
else
{
lean_dec_ref_known(v_a_593_, 2);
lean_dec(v___y_589_);
lean_dec_ref(v___y_588_);
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
lean_dec(v___y_583_);
lean_dec_ref(v___y_582_);
lean_dec(v___y_581_);
lean_dec_ref(v___y_580_);
lean_dec_ref(v___f_579_);
return v___x_592_;
}
}
}
else
{
lean_dec(v___y_589_);
lean_dec_ref(v___y_588_);
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
lean_dec(v___y_583_);
lean_dec_ref(v___y_582_);
lean_dec(v___y_581_);
lean_dec_ref(v___y_580_);
lean_dec_ref(v___f_579_);
return v___x_592_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__7___boxed(lean_object* v___x_665_, lean_object* v___f_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_){
_start:
{
lean_object* v_res_678_; 
v_res_678_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__7(v___x_665_, v___f_666_, v___y_667_, v___y_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_);
lean_dec_ref(v___x_665_);
return v_res_678_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__8(lean_object* v___x_679_, lean_object* v___f_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_){
_start:
{
lean_object* v___x_692_; lean_object* v___x_693_; 
v___x_692_ = lean_box(0);
v___x_693_ = l_Lean_Meta_Sym_DSimp_evalGround___redArg(v___x_679_, v___y_681_, v___y_685_, v___y_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_);
if (lean_ptr_tag(v___x_693_) == 0)
{
lean_object* v_a_694_; 
v_a_694_ = lean_ctor_get(v___x_693_, 0);
lean_inc(v_a_694_);
if (lean_obj_tag(v_a_694_) == 0)
{
uint8_t v_done_695_; 
v_done_695_ = lean_ctor_get_uint8(v_a_694_, 0);
lean_dec_ref_known(v_a_694_, 0);
if (v_done_695_ == 0)
{
lean_object* v___x_696_; 
lean_dec_ref_known(v___x_693_, 1);
v___x_696_ = lean_apply_12(v___f_680_, v___x_692_, v___y_681_, v___y_682_, v___y_683_, v___y_684_, v___y_685_, v___y_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_, lean_box(0));
return v___x_696_;
}
else
{
lean_dec(v___y_690_);
lean_dec_ref(v___y_689_);
lean_dec(v___y_688_);
lean_dec_ref(v___y_687_);
lean_dec(v___y_686_);
lean_dec_ref(v___y_685_);
lean_dec(v___y_684_);
lean_dec_ref(v___y_683_);
lean_dec(v___y_682_);
lean_dec_ref(v___y_681_);
lean_dec_ref(v___f_680_);
return v___x_693_;
}
}
else
{
uint8_t v_done_697_; 
lean_dec_ref(v___y_681_);
v_done_697_ = lean_ctor_get_uint8(v_a_694_, sizeof(void*)*1);
if (v_done_697_ == 0)
{
lean_object* v_e_x27_698_; lean_object* v___x_700_; uint8_t v_isShared_701_; uint8_t v_isSharedCheck_716_; 
lean_dec_ref_known(v___x_693_, 1);
v_e_x27_698_ = lean_ctor_get(v_a_694_, 0);
v_isSharedCheck_716_ = !lean_is_exclusive(v_a_694_);
if (v_isSharedCheck_716_ == 0)
{
v___x_700_ = v_a_694_;
v_isShared_701_ = v_isSharedCheck_716_;
goto v_resetjp_699_;
}
else
{
lean_inc(v_e_x27_698_);
lean_dec(v_a_694_);
v___x_700_ = lean_box(0);
v_isShared_701_ = v_isSharedCheck_716_;
goto v_resetjp_699_;
}
v_resetjp_699_:
{
lean_object* v___x_702_; 
lean_inc_ref(v_e_x27_698_);
v___x_702_ = lean_apply_12(v___f_680_, v___x_692_, v_e_x27_698_, v___y_682_, v___y_683_, v___y_684_, v___y_685_, v___y_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_, lean_box(0));
if (lean_ptr_tag(v___x_702_) == 0)
{
lean_object* v_a_703_; 
v_a_703_ = lean_ctor_get(v___x_702_, 0);
lean_inc(v_a_703_);
if (lean_obj_tag(v_a_703_) == 0)
{
lean_object* v___x_705_; uint8_t v_isShared_706_; uint8_t v_isSharedCheck_714_; 
v_isSharedCheck_714_ = !lean_is_exclusive(v___x_702_);
if (v_isSharedCheck_714_ == 0)
{
lean_object* v_unused_715_; 
v_unused_715_ = lean_ctor_get(v___x_702_, 0);
lean_dec(v_unused_715_);
v___x_705_ = v___x_702_;
v_isShared_706_ = v_isSharedCheck_714_;
goto v_resetjp_704_;
}
else
{
lean_dec(v___x_702_);
v___x_705_ = lean_box(0);
v_isShared_706_ = v_isSharedCheck_714_;
goto v_resetjp_704_;
}
v_resetjp_704_:
{
uint8_t v_done_707_; lean_object* v___x_709_; 
v_done_707_ = lean_ctor_get_uint8(v_a_703_, 0);
lean_dec_ref_known(v_a_703_, 0);
if (v_isShared_701_ == 0)
{
v___x_709_ = v___x_700_;
goto v_reusejp_708_;
}
else
{
lean_object* v_reuseFailAlloc_713_; 
v_reuseFailAlloc_713_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_713_, 0, v_e_x27_698_);
v___x_709_ = v_reuseFailAlloc_713_;
goto v_reusejp_708_;
}
v_reusejp_708_:
{
lean_object* v___x_711_; 
lean_ctor_set_uint8(v___x_709_, sizeof(void*)*1, v_done_707_);
if (v_isShared_706_ == 0)
{
lean_ctor_set(v___x_705_, 0, v___x_709_);
v___x_711_ = v___x_705_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_712_; 
v_reuseFailAlloc_712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_712_, 0, v___x_709_);
v___x_711_ = v_reuseFailAlloc_712_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
return v___x_711_;
}
}
}
}
else
{
lean_dec_ref_known(v_a_703_, 1);
lean_del_object(v___x_700_);
lean_dec_ref(v_e_x27_698_);
return v___x_702_;
}
}
else
{
lean_del_object(v___x_700_);
lean_dec_ref(v_e_x27_698_);
return v___x_702_;
}
}
}
else
{
lean_dec_ref_known(v_a_694_, 1);
lean_dec(v___y_690_);
lean_dec_ref(v___y_689_);
lean_dec(v___y_688_);
lean_dec_ref(v___y_687_);
lean_dec(v___y_686_);
lean_dec_ref(v___y_685_);
lean_dec(v___y_684_);
lean_dec_ref(v___y_683_);
lean_dec(v___y_682_);
lean_dec_ref(v___f_680_);
return v___x_693_;
}
}
}
else
{
lean_dec(v___y_690_);
lean_dec_ref(v___y_689_);
lean_dec(v___y_688_);
lean_dec_ref(v___y_687_);
lean_dec(v___y_686_);
lean_dec_ref(v___y_685_);
lean_dec(v___y_684_);
lean_dec_ref(v___y_683_);
lean_dec(v___y_682_);
lean_dec_ref(v___y_681_);
lean_dec_ref(v___f_680_);
return v___x_693_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__8___boxed(lean_object* v___x_717_, lean_object* v___f_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_){
_start:
{
lean_object* v_res_730_; 
v_res_730_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__8(v___x_717_, v___f_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_);
lean_dec_ref(v___x_717_);
return v_res_730_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___redArg(lean_object* v_x_731_){
_start:
{
if (lean_ptr_tag(v_x_731_) == 0)
{
lean_object* v_a_733_; lean_object* v___x_735_; uint8_t v_isShared_736_; uint8_t v_isSharedCheck_740_; 
v_a_733_ = lean_ctor_get(v_x_731_, 0);
v_isSharedCheck_740_ = !lean_is_exclusive(v_x_731_);
if (v_isSharedCheck_740_ == 0)
{
v___x_735_ = v_x_731_;
v_isShared_736_ = v_isSharedCheck_740_;
goto v_resetjp_734_;
}
else
{
lean_inc(v_a_733_);
lean_dec(v_x_731_);
v___x_735_ = lean_box(0);
v_isShared_736_ = v_isSharedCheck_740_;
goto v_resetjp_734_;
}
v_resetjp_734_:
{
lean_object* v___x_738_; 
if (v_isShared_736_ == 0)
{
lean_ctor_set_tag(v___x_735_, 1);
v___x_738_ = v___x_735_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_739_; 
v_reuseFailAlloc_739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_739_, 0, v_a_733_);
v___x_738_ = v_reuseFailAlloc_739_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
return v___x_738_;
}
}
}
else
{
lean_object* v_a_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_748_; 
v_a_741_ = lean_ctor_get(v_x_731_, 0);
v_isSharedCheck_748_ = !lean_is_exclusive(v_x_731_);
if (v_isSharedCheck_748_ == 0)
{
v___x_743_ = v_x_731_;
v_isShared_744_ = v_isSharedCheck_748_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_a_741_);
lean_dec(v_x_731_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_748_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
lean_object* v___x_746_; 
if (v_isShared_744_ == 0)
{
lean_ctor_set_tag(v___x_743_, 0);
v___x_746_ = v___x_743_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v_a_741_);
v___x_746_ = v_reuseFailAlloc_747_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
return v___x_746_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___redArg___boxed(lean_object* v_x_749_, lean_object* v___y_750_){
_start:
{
lean_object* v_res_751_; 
v_res_751_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___redArg(v_x_749_);
return v_res_751_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__8(lean_object* v_e_752_){
_start:
{
if (lean_ptr_tag(v_e_752_) == 0)
{
uint8_t v___x_753_; 
v___x_753_ = 2;
return v___x_753_;
}
else
{
uint8_t v___x_754_; 
v___x_754_ = 0;
return v___x_754_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__8___boxed(lean_object* v_e_755_){
_start:
{
uint8_t v_res_756_; lean_object* v_r_757_; 
v_res_756_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__8(v_e_755_);
lean_dec_ref(v_e_755_);
v_r_757_ = lean_box(v_res_756_);
return v_r_757_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1_spec__1(lean_object* v_msgData_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_){
_start:
{
lean_object* v___x_764_; lean_object* v_env_765_; uint8_t v___x_766_; lean_object* v_env_767_; lean_object* v___x_768_; lean_object* v_toCold_769_; lean_object* v_mctx_770_; lean_object* v_lctx_771_; lean_object* v_options_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; 
v___x_764_ = lean_st_ref_get(v___y_762_);
v_env_765_ = lean_ctor_get(v___x_764_, 0);
lean_inc_ref(v_env_765_);
lean_dec(v___x_764_);
v___x_766_ = 0;
v_env_767_ = l_Lean_Environment_setRecordingDeps(v_env_765_, v___x_766_);
v___x_768_ = lean_st_ref_get(v___y_760_);
v_toCold_769_ = lean_ctor_get(v___y_761_, 0);
v_mctx_770_ = lean_ctor_get(v___x_768_, 0);
lean_inc_ref(v_mctx_770_);
lean_dec(v___x_768_);
v_lctx_771_ = lean_ctor_get(v___y_759_, 2);
v_options_772_ = lean_ctor_get(v_toCold_769_, 2);
lean_inc_ref(v_options_772_);
lean_inc_ref(v_lctx_771_);
v___x_773_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_773_, 0, v_env_767_);
lean_ctor_set(v___x_773_, 1, v_mctx_770_);
lean_ctor_set(v___x_773_, 2, v_lctx_771_);
lean_ctor_set(v___x_773_, 3, v_options_772_);
v___x_774_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_774_, 0, v___x_773_);
lean_ctor_set(v___x_774_, 1, v_msgData_758_);
v___x_775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_775_, 0, v___x_774_);
return v___x_775_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1_spec__1___boxed(lean_object* v_msgData_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_){
_start:
{
lean_object* v_res_782_; 
v_res_782_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1_spec__1(v_msgData_776_, v___y_777_, v___y_778_, v___y_779_, v___y_780_);
lean_dec(v___y_780_);
lean_dec_ref(v___y_779_);
lean_dec(v___y_778_);
lean_dec_ref(v___y_777_);
return v_res_782_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6_spec__7(size_t v_sz_783_, size_t v_i_784_, lean_object* v_bs_785_){
_start:
{
uint8_t v___x_786_; 
v___x_786_ = lean_usize_dec_lt(v_i_784_, v_sz_783_);
if (v___x_786_ == 0)
{
return v_bs_785_;
}
else
{
lean_object* v_v_787_; lean_object* v_msg_788_; lean_object* v___x_789_; lean_object* v_bs_x27_790_; size_t v___x_791_; size_t v___x_792_; lean_object* v___x_793_; 
v_v_787_ = lean_array_uget_borrowed(v_bs_785_, v_i_784_);
v_msg_788_ = lean_ctor_get(v_v_787_, 1);
lean_inc_ref(v_msg_788_);
v___x_789_ = lean_unsigned_to_nat(0u);
v_bs_x27_790_ = lean_array_uset(v_bs_785_, v_i_784_, v___x_789_);
v___x_791_ = ((size_t)1ULL);
v___x_792_ = lean_usize_add(v_i_784_, v___x_791_);
v___x_793_ = lean_array_uset(v_bs_x27_790_, v_i_784_, v_msg_788_);
v_i_784_ = v___x_792_;
v_bs_785_ = v___x_793_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6_spec__7___boxed(lean_object* v_sz_795_, lean_object* v_i_796_, lean_object* v_bs_797_){
_start:
{
size_t v_sz_boxed_798_; size_t v_i_boxed_799_; lean_object* v_res_800_; 
v_sz_boxed_798_ = lean_unbox_usize(v_sz_795_);
lean_dec(v_sz_795_);
v_i_boxed_799_ = lean_unbox_usize(v_i_796_);
lean_dec(v_i_796_);
v_res_800_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6_spec__7(v_sz_boxed_798_, v_i_boxed_799_, v_bs_797_);
return v_res_800_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___redArg(lean_object* v_oldTraces_801_, lean_object* v_data_802_, lean_object* v_ref_803_, lean_object* v_msg_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_){
_start:
{
lean_object* v_toCold_810_; lean_object* v_currRecDepth_811_; lean_object* v_ref_812_; uint16_t v_optionFlags_813_; uint8_t v_suppressElabErrors_814_; uint8_t v_checkDeprecated_815_; uint8_t v_isRecordingDeps_816_; lean_object* v_ref_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v_traceState_820_; lean_object* v_traces_821_; lean_object* v___x_822_; size_t v_sz_823_; size_t v___x_824_; lean_object* v___x_825_; lean_object* v_msg_826_; lean_object* v___x_827_; lean_object* v_a_828_; lean_object* v___x_830_; uint8_t v_isShared_831_; uint8_t v_isSharedCheck_866_; 
v_toCold_810_ = lean_ctor_get(v___y_807_, 0);
v_currRecDepth_811_ = lean_ctor_get(v___y_807_, 1);
v_ref_812_ = lean_ctor_get(v___y_807_, 2);
v_optionFlags_813_ = lean_ctor_get_uint16(v___y_807_, sizeof(void*)*3);
v_suppressElabErrors_814_ = lean_ctor_get_uint8(v___y_807_, sizeof(void*)*3 + 2);
v_checkDeprecated_815_ = lean_ctor_get_uint8(v___y_807_, sizeof(void*)*3 + 3);
v_isRecordingDeps_816_ = lean_ctor_get_uint8(v___y_807_, sizeof(void*)*3 + 4);
v_ref_817_ = l_Lean_replaceRef(v_ref_803_, v_ref_812_);
lean_inc(v_currRecDepth_811_);
lean_inc_ref(v_toCold_810_);
v___x_818_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_818_, 0, v_toCold_810_);
lean_ctor_set(v___x_818_, 1, v_currRecDepth_811_);
lean_ctor_set(v___x_818_, 2, v_ref_817_);
lean_ctor_set_uint16(v___x_818_, sizeof(void*)*3, v_optionFlags_813_);
lean_ctor_set_uint8(v___x_818_, sizeof(void*)*3 + 2, v_suppressElabErrors_814_);
lean_ctor_set_uint8(v___x_818_, sizeof(void*)*3 + 3, v_checkDeprecated_815_);
lean_ctor_set_uint8(v___x_818_, sizeof(void*)*3 + 4, v_isRecordingDeps_816_);
v___x_819_ = lean_st_ref_get(v___y_808_);
v_traceState_820_ = lean_ctor_get(v___x_819_, 4);
lean_inc_ref(v_traceState_820_);
lean_dec(v___x_819_);
v_traces_821_ = lean_ctor_get(v_traceState_820_, 0);
lean_inc_ref(v_traces_821_);
lean_dec_ref(v_traceState_820_);
v___x_822_ = l_Lean_PersistentArray_toArray___redArg(v_traces_821_);
lean_dec_ref(v_traces_821_);
v_sz_823_ = lean_array_size(v___x_822_);
v___x_824_ = ((size_t)0ULL);
v___x_825_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6_spec__7(v_sz_823_, v___x_824_, v___x_822_);
v_msg_826_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_826_, 0, v_data_802_);
lean_ctor_set(v_msg_826_, 1, v_msg_804_);
lean_ctor_set(v_msg_826_, 2, v___x_825_);
v___x_827_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1_spec__1(v_msg_826_, v___y_805_, v___y_806_, v___x_818_, v___y_808_);
lean_dec_ref_known(v___x_818_, 3);
v_a_828_ = lean_ctor_get(v___x_827_, 0);
v_isSharedCheck_866_ = !lean_is_exclusive(v___x_827_);
if (v_isSharedCheck_866_ == 0)
{
v___x_830_ = v___x_827_;
v_isShared_831_ = v_isSharedCheck_866_;
goto v_resetjp_829_;
}
else
{
lean_inc(v_a_828_);
lean_dec(v___x_827_);
v___x_830_ = lean_box(0);
v_isShared_831_ = v_isSharedCheck_866_;
goto v_resetjp_829_;
}
v_resetjp_829_:
{
lean_object* v___x_832_; lean_object* v_traceState_833_; lean_object* v_env_834_; lean_object* v_nextMacroScope_835_; lean_object* v_ngen_836_; lean_object* v_auxDeclNGen_837_; lean_object* v_cache_838_; lean_object* v_recordedDeps_839_; lean_object* v_messages_840_; lean_object* v_infoState_841_; lean_object* v_snapshotTasks_842_; lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_865_; 
v___x_832_ = lean_st_ref_take(v___y_808_);
v_traceState_833_ = lean_ctor_get(v___x_832_, 4);
v_env_834_ = lean_ctor_get(v___x_832_, 0);
v_nextMacroScope_835_ = lean_ctor_get(v___x_832_, 1);
v_ngen_836_ = lean_ctor_get(v___x_832_, 2);
v_auxDeclNGen_837_ = lean_ctor_get(v___x_832_, 3);
v_cache_838_ = lean_ctor_get(v___x_832_, 5);
v_recordedDeps_839_ = lean_ctor_get(v___x_832_, 6);
v_messages_840_ = lean_ctor_get(v___x_832_, 7);
v_infoState_841_ = lean_ctor_get(v___x_832_, 8);
v_snapshotTasks_842_ = lean_ctor_get(v___x_832_, 9);
v_isSharedCheck_865_ = !lean_is_exclusive(v___x_832_);
if (v_isSharedCheck_865_ == 0)
{
v___x_844_ = v___x_832_;
v_isShared_845_ = v_isSharedCheck_865_;
goto v_resetjp_843_;
}
else
{
lean_inc(v_snapshotTasks_842_);
lean_inc(v_infoState_841_);
lean_inc(v_messages_840_);
lean_inc(v_recordedDeps_839_);
lean_inc(v_cache_838_);
lean_inc(v_traceState_833_);
lean_inc(v_auxDeclNGen_837_);
lean_inc(v_ngen_836_);
lean_inc(v_nextMacroScope_835_);
lean_inc(v_env_834_);
lean_dec(v___x_832_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_865_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
uint64_t v_tid_846_; lean_object* v___x_848_; uint8_t v_isShared_849_; uint8_t v_isSharedCheck_863_; 
v_tid_846_ = lean_ctor_get_uint64(v_traceState_833_, sizeof(void*)*1);
v_isSharedCheck_863_ = !lean_is_exclusive(v_traceState_833_);
if (v_isSharedCheck_863_ == 0)
{
lean_object* v_unused_864_; 
v_unused_864_ = lean_ctor_get(v_traceState_833_, 0);
lean_dec(v_unused_864_);
v___x_848_ = v_traceState_833_;
v_isShared_849_ = v_isSharedCheck_863_;
goto v_resetjp_847_;
}
else
{
lean_dec(v_traceState_833_);
v___x_848_ = lean_box(0);
v_isShared_849_ = v_isSharedCheck_863_;
goto v_resetjp_847_;
}
v_resetjp_847_:
{
lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_854_; 
v___x_850_ = lean_box(0);
v___x_851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_851_, 0, v_ref_803_);
lean_ctor_set(v___x_851_, 1, v_a_828_);
v___x_852_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_801_, v___x_851_);
if (v_isShared_849_ == 0)
{
lean_ctor_set(v___x_848_, 0, v___x_852_);
v___x_854_ = v___x_848_;
goto v_reusejp_853_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v___x_852_);
lean_ctor_set_uint64(v_reuseFailAlloc_862_, sizeof(void*)*1, v_tid_846_);
v___x_854_ = v_reuseFailAlloc_862_;
goto v_reusejp_853_;
}
v_reusejp_853_:
{
lean_object* v___x_856_; 
if (v_isShared_845_ == 0)
{
lean_ctor_set(v___x_844_, 4, v___x_854_);
v___x_856_ = v___x_844_;
goto v_reusejp_855_;
}
else
{
lean_object* v_reuseFailAlloc_861_; 
v_reuseFailAlloc_861_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_861_, 0, v_env_834_);
lean_ctor_set(v_reuseFailAlloc_861_, 1, v_nextMacroScope_835_);
lean_ctor_set(v_reuseFailAlloc_861_, 2, v_ngen_836_);
lean_ctor_set(v_reuseFailAlloc_861_, 3, v_auxDeclNGen_837_);
lean_ctor_set(v_reuseFailAlloc_861_, 4, v___x_854_);
lean_ctor_set(v_reuseFailAlloc_861_, 5, v_cache_838_);
lean_ctor_set(v_reuseFailAlloc_861_, 6, v_recordedDeps_839_);
lean_ctor_set(v_reuseFailAlloc_861_, 7, v_messages_840_);
lean_ctor_set(v_reuseFailAlloc_861_, 8, v_infoState_841_);
lean_ctor_set(v_reuseFailAlloc_861_, 9, v_snapshotTasks_842_);
v___x_856_ = v_reuseFailAlloc_861_;
goto v_reusejp_855_;
}
v_reusejp_855_:
{
lean_object* v___x_857_; lean_object* v___x_859_; 
v___x_857_ = lean_st_ref_put(v___y_808_, v___x_856_);
if (v_isShared_831_ == 0)
{
lean_ctor_set(v___x_830_, 0, v___x_850_);
v___x_859_ = v___x_830_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_860_; 
v_reuseFailAlloc_860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_860_, 0, v___x_850_);
v___x_859_ = v_reuseFailAlloc_860_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
return v___x_859_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___redArg___boxed(lean_object* v_oldTraces_867_, lean_object* v_data_868_, lean_object* v_ref_869_, lean_object* v_msg_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_){
_start:
{
lean_object* v_res_876_; 
v_res_876_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___redArg(v_oldTraces_867_, v_data_868_, v_ref_869_, v_msg_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_);
lean_dec(v___y_874_);
lean_dec_ref(v___y_873_);
lean_dec(v___y_872_);
lean_dec_ref(v___y_871_);
return v_res_876_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__9(lean_object* v_opts_877_, lean_object* v_opt_878_){
_start:
{
lean_object* v_name_879_; lean_object* v_defValue_880_; lean_object* v_map_881_; lean_object* v___x_882_; 
v_name_879_ = lean_ctor_get(v_opt_878_, 0);
v_defValue_880_ = lean_ctor_get(v_opt_878_, 1);
v_map_881_ = lean_ctor_get(v_opts_877_, 0);
v___x_882_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_881_, v_name_879_);
if (!lean_is_scalar(v___x_882_))
{
lean_object* v_val_883_; 
v_val_883_ = lean_ctor_get(v___x_882_, 0);
lean_inc(v_val_883_);
lean_dec_ref_known(v___x_882_, 1);
if (lean_obj_tag(v_val_883_) == 3)
{
lean_object* v_v_884_; 
v_v_884_ = lean_ctor_get(v_val_883_, 0);
lean_inc(v_v_884_);
lean_dec_ref_known(v_val_883_, 1);
return v_v_884_;
}
else
{
lean_dec(v_val_883_);
lean_inc(v_defValue_880_);
return v_defValue_880_;
}
}
else
{
lean_inc(v_defValue_880_);
return v_defValue_880_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__9___boxed(lean_object* v_opts_885_, lean_object* v_opt_886_){
_start:
{
lean_object* v_res_887_; 
v_res_887_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__9(v_opts_885_, v_opt_886_);
lean_dec_ref(v_opt_886_);
lean_dec_ref(v_opts_885_);
return v_res_887_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__1(void){
_start:
{
lean_object* v___x_889_; lean_object* v___x_890_; 
v___x_889_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__0));
v___x_890_ = l_Lean_stringToMessageData(v___x_889_);
return v___x_890_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5(lean_object* v_cls_891_, uint8_t v_collapsed_892_, lean_object* v_tag_893_, lean_object* v_opts_894_, uint8_t v_clsEnabled_895_, lean_object* v_oldTraces_896_, lean_object* v_msg_897_, lean_object* v_resStartStop_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_){
_start:
{
lean_object* v_fst_911_; lean_object* v_snd_912_; lean_object* v___y_914_; lean_object* v___y_915_; lean_object* v_data_916_; lean_object* v_fst_919_; lean_object* v_snd_920_; lean_object* v___x_921_; uint8_t v___x_922_; lean_object* v___y_924_; lean_object* v_a_925_; uint8_t v___y_940_; double v___y_972_; 
v_fst_911_ = lean_ctor_get(v_resStartStop_898_, 0);
lean_inc(v_fst_911_);
v_snd_912_ = lean_ctor_get(v_resStartStop_898_, 1);
lean_inc(v_snd_912_);
lean_dec_ref(v_resStartStop_898_);
v_fst_919_ = lean_ctor_get(v_snd_912_, 0);
lean_inc(v_fst_919_);
v_snd_920_ = lean_ctor_get(v_snd_912_, 1);
lean_inc(v_snd_920_);
lean_dec(v_snd_912_);
v___x_921_ = l_Lean_trace_profiler;
v___x_922_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__4(v_opts_894_, v___x_921_);
if (v___x_922_ == 0)
{
v___y_940_ = v___x_922_;
goto v___jp_939_;
}
else
{
lean_object* v___x_977_; uint8_t v___x_978_; 
v___x_977_ = l_Lean_trace_profiler_useHeartbeats;
v___x_978_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__4(v_opts_894_, v___x_977_);
if (v___x_978_ == 0)
{
lean_object* v___x_979_; lean_object* v___x_980_; double v___x_981_; double v___x_982_; double v___x_983_; 
v___x_979_ = l_Lean_trace_profiler_threshold;
v___x_980_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__9(v_opts_894_, v___x_979_);
v___x_981_ = lean_float_of_nat(v___x_980_);
lean_dec(v___x_980_);
v___x_982_ = lean_float_of_bits(4652007308841189376ULL);
v___x_983_ = lean_float_div(v___x_981_, v___x_982_);
v___y_972_ = v___x_983_;
goto v___jp_971_;
}
else
{
lean_object* v___x_984_; lean_object* v___x_985_; double v___x_986_; 
v___x_984_ = l_Lean_trace_profiler_threshold;
v___x_985_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__9(v_opts_894_, v___x_984_);
v___x_986_ = lean_float_of_nat(v___x_985_);
lean_dec(v___x_985_);
v___y_972_ = v___x_986_;
goto v___jp_971_;
}
}
v___jp_913_:
{
lean_object* v___x_917_; 
lean_inc(v___y_914_);
v___x_917_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___redArg(v_oldTraces_896_, v_data_916_, v___y_914_, v___y_915_, v___y_906_, v___y_907_, v___y_908_, v___y_909_);
if (lean_ptr_tag(v___x_917_) == 0)
{
lean_object* v___x_918_; 
lean_dec_ref_known(v___x_917_, 1);
v___x_918_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___redArg(v_fst_911_);
return v___x_918_;
}
else
{
lean_dec(v_fst_911_);
return v___x_917_;
}
}
v___jp_923_:
{
uint8_t v_result_926_; lean_object* v___x_927_; lean_object* v___x_928_; double v___x_929_; lean_object* v_data_930_; 
v_result_926_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__8(v_fst_911_);
v___x_927_ = lean_box(v_result_926_);
v___x_928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_928_, 0, v___x_927_);
v___x_929_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_893_);
lean_inc_ref(v___x_928_);
lean_inc(v_cls_891_);
v_data_930_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_930_, 0, v_cls_891_);
lean_ctor_set(v_data_930_, 1, v___x_928_);
lean_ctor_set(v_data_930_, 2, v_tag_893_);
lean_ctor_set_float(v_data_930_, sizeof(void*)*3, v___x_929_);
lean_ctor_set_float(v_data_930_, sizeof(void*)*3 + 8, v___x_929_);
lean_ctor_set_uint8(v_data_930_, sizeof(void*)*3 + 16, v_collapsed_892_);
if (v___x_922_ == 0)
{
lean_dec_ref_known(v___x_928_, 1);
lean_dec(v_snd_920_);
lean_dec(v_fst_919_);
lean_dec_ref(v_tag_893_);
lean_dec(v_cls_891_);
v___y_914_ = v___y_924_;
v___y_915_ = v_a_925_;
v_data_916_ = v_data_930_;
goto v___jp_913_;
}
else
{
lean_object* v_data_931_; double v___x_932_; double v___x_933_; 
lean_dec_ref_known(v_data_930_, 3);
v_data_931_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_931_, 0, v_cls_891_);
lean_ctor_set(v_data_931_, 1, v___x_928_);
lean_ctor_set(v_data_931_, 2, v_tag_893_);
v___x_932_ = lean_unbox_float(v_fst_919_);
lean_dec(v_fst_919_);
lean_ctor_set_float(v_data_931_, sizeof(void*)*3, v___x_932_);
v___x_933_ = lean_unbox_float(v_snd_920_);
lean_dec(v_snd_920_);
lean_ctor_set_float(v_data_931_, sizeof(void*)*3 + 8, v___x_933_);
lean_ctor_set_uint8(v_data_931_, sizeof(void*)*3 + 16, v_collapsed_892_);
v___y_914_ = v___y_924_;
v___y_915_ = v_a_925_;
v_data_916_ = v_data_931_;
goto v___jp_913_;
}
}
v___jp_934_:
{
lean_object* v_ref_935_; lean_object* v___x_936_; 
v_ref_935_ = lean_ctor_get(v___y_908_, 2);
lean_inc(v___y_909_);
lean_inc_ref(v___y_908_);
lean_inc(v___y_907_);
lean_inc_ref(v___y_906_);
lean_inc(v___y_905_);
lean_inc_ref(v___y_904_);
lean_inc(v___y_903_);
lean_inc_ref(v___y_902_);
lean_inc(v___y_901_);
lean_inc(v___y_900_);
lean_inc_ref(v___y_899_);
lean_inc(v_fst_911_);
v___x_936_ = lean_apply_13(v_msg_897_, v_fst_911_, v___y_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, lean_box(0));
if (lean_ptr_tag(v___x_936_) == 0)
{
lean_object* v_a_937_; 
v_a_937_ = lean_ctor_get(v___x_936_, 0);
lean_inc(v_a_937_);
lean_dec_ref_known(v___x_936_, 1);
v___y_924_ = v_ref_935_;
v_a_925_ = v_a_937_;
goto v___jp_923_;
}
else
{
lean_object* v___x_938_; 
lean_dec_ref_known(v___x_936_, 1);
v___x_938_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___closed__1);
v___y_924_ = v_ref_935_;
v_a_925_ = v___x_938_;
goto v___jp_923_;
}
}
v___jp_939_:
{
if (v_clsEnabled_895_ == 0)
{
if (v___y_940_ == 0)
{
lean_object* v___x_941_; lean_object* v_traceState_942_; lean_object* v_env_943_; lean_object* v_nextMacroScope_944_; lean_object* v_ngen_945_; lean_object* v_auxDeclNGen_946_; lean_object* v_cache_947_; lean_object* v_recordedDeps_948_; lean_object* v_messages_949_; lean_object* v_infoState_950_; lean_object* v_snapshotTasks_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_970_; 
lean_dec(v_snd_920_);
lean_dec(v_fst_919_);
lean_dec_ref(v_msg_897_);
lean_dec_ref(v_tag_893_);
lean_dec(v_cls_891_);
v___x_941_ = lean_st_ref_take(v___y_909_);
v_traceState_942_ = lean_ctor_get(v___x_941_, 4);
v_env_943_ = lean_ctor_get(v___x_941_, 0);
v_nextMacroScope_944_ = lean_ctor_get(v___x_941_, 1);
v_ngen_945_ = lean_ctor_get(v___x_941_, 2);
v_auxDeclNGen_946_ = lean_ctor_get(v___x_941_, 3);
v_cache_947_ = lean_ctor_get(v___x_941_, 5);
v_recordedDeps_948_ = lean_ctor_get(v___x_941_, 6);
v_messages_949_ = lean_ctor_get(v___x_941_, 7);
v_infoState_950_ = lean_ctor_get(v___x_941_, 8);
v_snapshotTasks_951_ = lean_ctor_get(v___x_941_, 9);
v_isSharedCheck_970_ = !lean_is_exclusive(v___x_941_);
if (v_isSharedCheck_970_ == 0)
{
v___x_953_ = v___x_941_;
v_isShared_954_ = v_isSharedCheck_970_;
goto v_resetjp_952_;
}
else
{
lean_inc(v_snapshotTasks_951_);
lean_inc(v_infoState_950_);
lean_inc(v_messages_949_);
lean_inc(v_recordedDeps_948_);
lean_inc(v_cache_947_);
lean_inc(v_traceState_942_);
lean_inc(v_auxDeclNGen_946_);
lean_inc(v_ngen_945_);
lean_inc(v_nextMacroScope_944_);
lean_inc(v_env_943_);
lean_dec(v___x_941_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_970_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
uint64_t v_tid_955_; lean_object* v_traces_956_; lean_object* v___x_958_; uint8_t v_isShared_959_; uint8_t v_isSharedCheck_969_; 
v_tid_955_ = lean_ctor_get_uint64(v_traceState_942_, sizeof(void*)*1);
v_traces_956_ = lean_ctor_get(v_traceState_942_, 0);
v_isSharedCheck_969_ = !lean_is_exclusive(v_traceState_942_);
if (v_isSharedCheck_969_ == 0)
{
v___x_958_ = v_traceState_942_;
v_isShared_959_ = v_isSharedCheck_969_;
goto v_resetjp_957_;
}
else
{
lean_inc(v_traces_956_);
lean_dec(v_traceState_942_);
v___x_958_ = lean_box(0);
v_isShared_959_ = v_isSharedCheck_969_;
goto v_resetjp_957_;
}
v_resetjp_957_:
{
lean_object* v___x_960_; lean_object* v___x_962_; 
v___x_960_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_896_, v_traces_956_);
lean_dec_ref(v_traces_956_);
if (v_isShared_959_ == 0)
{
lean_ctor_set(v___x_958_, 0, v___x_960_);
v___x_962_ = v___x_958_;
goto v_reusejp_961_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v___x_960_);
lean_ctor_set_uint64(v_reuseFailAlloc_968_, sizeof(void*)*1, v_tid_955_);
v___x_962_ = v_reuseFailAlloc_968_;
goto v_reusejp_961_;
}
v_reusejp_961_:
{
lean_object* v___x_964_; 
if (v_isShared_954_ == 0)
{
lean_ctor_set(v___x_953_, 4, v___x_962_);
v___x_964_ = v___x_953_;
goto v_reusejp_963_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v_env_943_);
lean_ctor_set(v_reuseFailAlloc_967_, 1, v_nextMacroScope_944_);
lean_ctor_set(v_reuseFailAlloc_967_, 2, v_ngen_945_);
lean_ctor_set(v_reuseFailAlloc_967_, 3, v_auxDeclNGen_946_);
lean_ctor_set(v_reuseFailAlloc_967_, 4, v___x_962_);
lean_ctor_set(v_reuseFailAlloc_967_, 5, v_cache_947_);
lean_ctor_set(v_reuseFailAlloc_967_, 6, v_recordedDeps_948_);
lean_ctor_set(v_reuseFailAlloc_967_, 7, v_messages_949_);
lean_ctor_set(v_reuseFailAlloc_967_, 8, v_infoState_950_);
lean_ctor_set(v_reuseFailAlloc_967_, 9, v_snapshotTasks_951_);
v___x_964_ = v_reuseFailAlloc_967_;
goto v_reusejp_963_;
}
v_reusejp_963_:
{
lean_object* v___x_965_; lean_object* v___x_966_; 
v___x_965_ = lean_st_ref_put(v___y_909_, v___x_964_);
v___x_966_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___redArg(v_fst_911_);
return v___x_966_;
}
}
}
}
}
else
{
goto v___jp_934_;
}
}
else
{
goto v___jp_934_;
}
}
v___jp_971_:
{
double v___x_973_; double v___x_974_; double v___x_975_; uint8_t v___x_976_; 
v___x_973_ = lean_unbox_float(v_snd_920_);
v___x_974_ = lean_unbox_float(v_fst_919_);
v___x_975_ = lean_float_sub(v___x_973_, v___x_974_);
v___x_976_ = lean_float_decLt(v___y_972_, v___x_975_);
v___y_940_ = v___x_976_;
goto v___jp_939_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5___boxed(lean_object** _args){
lean_object* v_cls_987_ = _args[0];
lean_object* v_collapsed_988_ = _args[1];
lean_object* v_tag_989_ = _args[2];
lean_object* v_opts_990_ = _args[3];
lean_object* v_clsEnabled_991_ = _args[4];
lean_object* v_oldTraces_992_ = _args[5];
lean_object* v_msg_993_ = _args[6];
lean_object* v_resStartStop_994_ = _args[7];
lean_object* v___y_995_ = _args[8];
lean_object* v___y_996_ = _args[9];
lean_object* v___y_997_ = _args[10];
lean_object* v___y_998_ = _args[11];
lean_object* v___y_999_ = _args[12];
lean_object* v___y_1000_ = _args[13];
lean_object* v___y_1001_ = _args[14];
lean_object* v___y_1002_ = _args[15];
lean_object* v___y_1003_ = _args[16];
lean_object* v___y_1004_ = _args[17];
lean_object* v___y_1005_ = _args[18];
lean_object* v___y_1006_ = _args[19];
_start:
{
uint8_t v_collapsed_boxed_1007_; uint8_t v_clsEnabled_boxed_1008_; lean_object* v_res_1009_; 
v_collapsed_boxed_1007_ = lean_unbox(v_collapsed_988_);
v_clsEnabled_boxed_1008_ = lean_unbox(v_clsEnabled_991_);
v_res_1009_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5(v_cls_987_, v_collapsed_boxed_1007_, v_tag_989_, v_opts_990_, v_clsEnabled_boxed_1008_, v_oldTraces_992_, v_msg_993_, v_resStartStop_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_, v___y_1005_);
lean_dec(v___y_1005_);
lean_dec_ref(v___y_1004_);
lean_dec(v___y_1003_);
lean_dec_ref(v___y_1002_);
lean_dec(v___y_1001_);
lean_dec_ref(v___y_1000_);
lean_dec(v___y_999_);
lean_dec_ref(v___y_998_);
lean_dec(v___y_997_);
lean_dec(v___y_996_);
lean_dec_ref(v___y_995_);
lean_dec_ref(v_opts_990_);
return v_res_1009_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg(lean_object* v_cls_1013_, lean_object* v_msg_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_){
_start:
{
lean_object* v_ref_1020_; lean_object* v___x_1021_; lean_object* v_a_1022_; lean_object* v___x_1024_; uint8_t v_isShared_1025_; uint8_t v_isSharedCheck_1067_; 
v_ref_1020_ = lean_ctor_get(v___y_1017_, 2);
v___x_1021_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1_spec__1(v_msg_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
v_a_1022_ = lean_ctor_get(v___x_1021_, 0);
v_isSharedCheck_1067_ = !lean_is_exclusive(v___x_1021_);
if (v_isSharedCheck_1067_ == 0)
{
v___x_1024_ = v___x_1021_;
v_isShared_1025_ = v_isSharedCheck_1067_;
goto v_resetjp_1023_;
}
else
{
lean_inc(v_a_1022_);
lean_dec(v___x_1021_);
v___x_1024_ = lean_box(0);
v_isShared_1025_ = v_isSharedCheck_1067_;
goto v_resetjp_1023_;
}
v_resetjp_1023_:
{
lean_object* v___x_1026_; lean_object* v_traceState_1027_; lean_object* v_env_1028_; lean_object* v_nextMacroScope_1029_; lean_object* v_ngen_1030_; lean_object* v_auxDeclNGen_1031_; lean_object* v_cache_1032_; lean_object* v_recordedDeps_1033_; lean_object* v_messages_1034_; lean_object* v_infoState_1035_; lean_object* v_snapshotTasks_1036_; lean_object* v___x_1038_; uint8_t v_isShared_1039_; uint8_t v_isSharedCheck_1066_; 
v___x_1026_ = lean_st_ref_take(v___y_1018_);
v_traceState_1027_ = lean_ctor_get(v___x_1026_, 4);
v_env_1028_ = lean_ctor_get(v___x_1026_, 0);
v_nextMacroScope_1029_ = lean_ctor_get(v___x_1026_, 1);
v_ngen_1030_ = lean_ctor_get(v___x_1026_, 2);
v_auxDeclNGen_1031_ = lean_ctor_get(v___x_1026_, 3);
v_cache_1032_ = lean_ctor_get(v___x_1026_, 5);
v_recordedDeps_1033_ = lean_ctor_get(v___x_1026_, 6);
v_messages_1034_ = lean_ctor_get(v___x_1026_, 7);
v_infoState_1035_ = lean_ctor_get(v___x_1026_, 8);
v_snapshotTasks_1036_ = lean_ctor_get(v___x_1026_, 9);
v_isSharedCheck_1066_ = !lean_is_exclusive(v___x_1026_);
if (v_isSharedCheck_1066_ == 0)
{
v___x_1038_ = v___x_1026_;
v_isShared_1039_ = v_isSharedCheck_1066_;
goto v_resetjp_1037_;
}
else
{
lean_inc(v_snapshotTasks_1036_);
lean_inc(v_infoState_1035_);
lean_inc(v_messages_1034_);
lean_inc(v_recordedDeps_1033_);
lean_inc(v_cache_1032_);
lean_inc(v_traceState_1027_);
lean_inc(v_auxDeclNGen_1031_);
lean_inc(v_ngen_1030_);
lean_inc(v_nextMacroScope_1029_);
lean_inc(v_env_1028_);
lean_dec(v___x_1026_);
v___x_1038_ = lean_box(0);
v_isShared_1039_ = v_isSharedCheck_1066_;
goto v_resetjp_1037_;
}
v_resetjp_1037_:
{
uint64_t v_tid_1040_; lean_object* v_traces_1041_; lean_object* v___x_1043_; uint8_t v_isShared_1044_; uint8_t v_isSharedCheck_1065_; 
v_tid_1040_ = lean_ctor_get_uint64(v_traceState_1027_, sizeof(void*)*1);
v_traces_1041_ = lean_ctor_get(v_traceState_1027_, 0);
v_isSharedCheck_1065_ = !lean_is_exclusive(v_traceState_1027_);
if (v_isSharedCheck_1065_ == 0)
{
v___x_1043_ = v_traceState_1027_;
v_isShared_1044_ = v_isSharedCheck_1065_;
goto v_resetjp_1042_;
}
else
{
lean_inc(v_traces_1041_);
lean_dec(v_traceState_1027_);
v___x_1043_ = lean_box(0);
v_isShared_1044_ = v_isSharedCheck_1065_;
goto v_resetjp_1042_;
}
v_resetjp_1042_:
{
lean_object* v___x_1045_; lean_object* v___x_1046_; double v___x_1047_; uint8_t v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1056_; 
v___x_1045_ = lean_box(0);
v___x_1046_ = lean_box(0);
v___x_1047_ = lean_float_of_bits(0ULL);
v___x_1048_ = 0;
v___x_1049_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__0));
v___x_1050_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1050_, 0, v_cls_1013_);
lean_ctor_set(v___x_1050_, 1, v___x_1046_);
lean_ctor_set(v___x_1050_, 2, v___x_1049_);
lean_ctor_set_float(v___x_1050_, sizeof(void*)*3, v___x_1047_);
lean_ctor_set_float(v___x_1050_, sizeof(void*)*3 + 8, v___x_1047_);
lean_ctor_set_uint8(v___x_1050_, sizeof(void*)*3 + 16, v___x_1048_);
v___x_1051_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__1));
v___x_1052_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_1052_, 0, v___x_1050_);
lean_ctor_set(v___x_1052_, 1, v_a_1022_);
lean_ctor_set(v___x_1052_, 2, v___x_1051_);
lean_inc(v_ref_1020_);
v___x_1053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1053_, 0, v_ref_1020_);
lean_ctor_set(v___x_1053_, 1, v___x_1052_);
v___x_1054_ = l_Lean_PersistentArray_push___redArg(v_traces_1041_, v___x_1053_);
if (v_isShared_1044_ == 0)
{
lean_ctor_set(v___x_1043_, 0, v___x_1054_);
v___x_1056_ = v___x_1043_;
goto v_reusejp_1055_;
}
else
{
lean_object* v_reuseFailAlloc_1064_; 
v_reuseFailAlloc_1064_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1064_, 0, v___x_1054_);
lean_ctor_set_uint64(v_reuseFailAlloc_1064_, sizeof(void*)*1, v_tid_1040_);
v___x_1056_ = v_reuseFailAlloc_1064_;
goto v_reusejp_1055_;
}
v_reusejp_1055_:
{
lean_object* v___x_1058_; 
if (v_isShared_1039_ == 0)
{
lean_ctor_set(v___x_1038_, 4, v___x_1056_);
v___x_1058_ = v___x_1038_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1063_; 
v_reuseFailAlloc_1063_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1063_, 0, v_env_1028_);
lean_ctor_set(v_reuseFailAlloc_1063_, 1, v_nextMacroScope_1029_);
lean_ctor_set(v_reuseFailAlloc_1063_, 2, v_ngen_1030_);
lean_ctor_set(v_reuseFailAlloc_1063_, 3, v_auxDeclNGen_1031_);
lean_ctor_set(v_reuseFailAlloc_1063_, 4, v___x_1056_);
lean_ctor_set(v_reuseFailAlloc_1063_, 5, v_cache_1032_);
lean_ctor_set(v_reuseFailAlloc_1063_, 6, v_recordedDeps_1033_);
lean_ctor_set(v_reuseFailAlloc_1063_, 7, v_messages_1034_);
lean_ctor_set(v_reuseFailAlloc_1063_, 8, v_infoState_1035_);
lean_ctor_set(v_reuseFailAlloc_1063_, 9, v_snapshotTasks_1036_);
v___x_1058_ = v_reuseFailAlloc_1063_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
lean_object* v___x_1059_; lean_object* v___x_1061_; 
v___x_1059_ = lean_st_ref_put(v___y_1018_, v___x_1058_);
if (v_isShared_1025_ == 0)
{
lean_ctor_set(v___x_1024_, 0, v___x_1045_);
v___x_1061_ = v___x_1024_;
goto v_reusejp_1060_;
}
else
{
lean_object* v_reuseFailAlloc_1062_; 
v_reuseFailAlloc_1062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1062_, 0, v___x_1045_);
v___x_1061_ = v_reuseFailAlloc_1062_;
goto v_reusejp_1060_;
}
v_reusejp_1060_:
{
return v___x_1061_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___boxed(lean_object* v_cls_1068_, lean_object* v_msg_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_){
_start:
{
lean_object* v_res_1075_; 
v_res_1075_ = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg(v_cls_1068_, v_msg_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_);
lean_dec(v___y_1073_);
lean_dec_ref(v___y_1072_);
lean_dec(v___y_1071_);
lean_dec_ref(v___y_1070_);
return v_res_1075_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5(void){
_start:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v___x_1085_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2));
v___x_1086_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__4));
v___x_1087_ = l_Lean_Name_append(v___x_1086_, v___x_1085_);
return v___x_1087_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__7(void){
_start:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1089_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__6));
v___x_1090_ = l_Lean_stringToMessageData(v___x_1089_);
return v___x_1090_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2(lean_object* v_as_1091_, size_t v_sz_1092_, size_t v_i_1093_, lean_object* v_b_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_){
_start:
{
lean_object* v_a_1108_; uint8_t v___x_1112_; 
v___x_1112_ = lean_usize_dec_lt(v_i_1093_, v_sz_1092_);
if (v___x_1112_ == 0)
{
lean_object* v___x_1113_; 
v___x_1113_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1113_, 0, v_b_1094_);
return v___x_1113_;
}
else
{
lean_object* v_a_1114_; lean_object* v_toCold_1115_; lean_object* v_options_1116_; lean_object* v_fst_1117_; lean_object* v_snd_1118_; lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1138_; 
v_a_1114_ = lean_array_uget(v_as_1091_, v_i_1093_);
v_toCold_1115_ = lean_ctor_get(v___y_1104_, 0);
v_options_1116_ = lean_ctor_get(v_toCold_1115_, 2);
v_fst_1117_ = lean_ctor_get(v_a_1114_, 0);
v_snd_1118_ = lean_ctor_get(v_a_1114_, 1);
v_isSharedCheck_1138_ = !lean_is_exclusive(v_a_1114_);
if (v_isSharedCheck_1138_ == 0)
{
v___x_1120_ = v_a_1114_;
v_isShared_1121_ = v_isSharedCheck_1138_;
goto v_resetjp_1119_;
}
else
{
lean_inc(v_snd_1118_);
lean_inc(v_fst_1117_);
lean_dec(v_a_1114_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1138_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
lean_object* v_inheritedTraceOptions_1122_; uint8_t v_hasTrace_1123_; lean_object* v___x_1124_; 
v_inheritedTraceOptions_1122_ = lean_ctor_get(v_toCold_1115_, 11);
v_hasTrace_1123_ = lean_ctor_get_uint8(v_options_1116_, sizeof(void*)*1);
v___x_1124_ = lean_box(0);
if (v_hasTrace_1123_ == 0)
{
lean_del_object(v___x_1120_);
lean_dec(v_snd_1118_);
lean_dec(v_fst_1117_);
v_a_1108_ = v___x_1124_;
goto v___jp_1107_;
}
else
{
lean_object* v___x_1125_; lean_object* v___x_1126_; uint8_t v___x_1127_; 
v___x_1125_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2));
v___x_1126_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5);
v___x_1127_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1122_, v_options_1116_, v___x_1126_);
if (v___x_1127_ == 0)
{
lean_del_object(v___x_1120_);
lean_dec(v_snd_1118_);
lean_dec(v_fst_1117_);
v_a_1108_ = v___x_1124_;
goto v___jp_1107_;
}
else
{
lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1131_; 
v___x_1128_ = l_Lean_MessageData_ofName(v_fst_1117_);
v___x_1129_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__7);
if (v_isShared_1121_ == 0)
{
lean_ctor_set_tag(v___x_1120_, 7);
lean_ctor_set(v___x_1120_, 1, v___x_1129_);
lean_ctor_set(v___x_1120_, 0, v___x_1128_);
v___x_1131_ = v___x_1120_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1137_; 
v_reuseFailAlloc_1137_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1137_, 0, v___x_1128_);
lean_ctor_set(v_reuseFailAlloc_1137_, 1, v___x_1129_);
v___x_1131_ = v_reuseFailAlloc_1137_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; 
v___x_1132_ = l_Nat_reprFast(v_snd_1118_);
lean_dec(v_snd_1118_);
v___x_1133_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1133_, 0, v___x_1132_);
v___x_1134_ = l_Lean_MessageData_ofFormat(v___x_1133_);
v___x_1135_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1135_, 0, v___x_1131_);
lean_ctor_set(v___x_1135_, 1, v___x_1134_);
v___x_1136_ = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg(v___x_1125_, v___x_1135_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_);
if (lean_ptr_tag(v___x_1136_) == 0)
{
lean_dec_ref_known(v___x_1136_, 1);
v_a_1108_ = v___x_1124_;
goto v___jp_1107_;
}
else
{
return v___x_1136_;
}
}
}
}
}
}
v___jp_1107_:
{
size_t v___x_1109_; size_t v___x_1110_; 
v___x_1109_ = ((size_t)1ULL);
v___x_1110_ = lean_usize_add(v_i_1093_, v___x_1109_);
v_i_1093_ = v___x_1110_;
v_b_1094_ = v_a_1108_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___boxed(lean_object* v_as_1139_, lean_object* v_sz_1140_, lean_object* v_i_1141_, lean_object* v_b_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_){
_start:
{
size_t v_sz_boxed_1155_; size_t v_i_boxed_1156_; lean_object* v_res_1157_; 
v_sz_boxed_1155_ = lean_unbox_usize(v_sz_1140_);
lean_dec(v_sz_1140_);
v_i_boxed_1156_ = lean_unbox_usize(v_i_1141_);
lean_dec(v_i_1141_);
v_res_1157_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2(v_as_1139_, v_sz_boxed_1155_, v_i_boxed_1156_, v_b_1142_, v___y_1143_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_);
lean_dec(v___y_1153_);
lean_dec_ref(v___y_1152_);
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v___y_1149_);
lean_dec_ref(v___y_1148_);
lean_dec(v___y_1147_);
lean_dec_ref(v___y_1146_);
lean_dec(v___y_1145_);
lean_dec(v___y_1144_);
lean_dec_ref(v___y_1143_);
lean_dec_ref(v_as_1139_);
return v_res_1157_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg___lam__0(lean_object* v_a_1158_, lean_object* v_b_1159_){
_start:
{
lean_object* v_snd_1160_; lean_object* v_snd_1161_; uint8_t v___x_1162_; 
v_snd_1160_ = lean_ctor_get(v_b_1159_, 1);
v_snd_1161_ = lean_ctor_get(v_a_1158_, 1);
v___x_1162_ = lean_nat_dec_lt(v_snd_1160_, v_snd_1161_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg___lam__0___boxed(lean_object* v_a_1163_, lean_object* v_b_1164_){
_start:
{
uint8_t v_res_1165_; lean_object* v_r_1166_; 
v_res_1165_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg___lam__0(v_a_1163_, v_b_1164_);
lean_dec_ref(v_b_1164_);
lean_dec_ref(v_a_1163_);
v_r_1166_ = lean_box(v_res_1165_);
return v_r_1166_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6_spec__11___redArg(lean_object* v_hi_1167_, lean_object* v_pivot_1168_, lean_object* v_as_1169_, lean_object* v_i_1170_, lean_object* v_k_1171_){
_start:
{
uint8_t v___x_1172_; 
v___x_1172_ = lean_nat_dec_lt(v_k_1171_, v_hi_1167_);
if (v___x_1172_ == 0)
{
lean_object* v___x_1173_; lean_object* v___x_1174_; 
lean_dec(v_k_1171_);
v___x_1173_ = lean_array_fswap(v_as_1169_, v_i_1170_, v_hi_1167_);
v___x_1174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1174_, 0, v_i_1170_);
lean_ctor_set(v___x_1174_, 1, v___x_1173_);
return v___x_1174_;
}
else
{
lean_object* v_snd_1175_; lean_object* v___x_1176_; lean_object* v_snd_1177_; uint8_t v___x_1178_; 
v_snd_1175_ = lean_ctor_get(v_pivot_1168_, 1);
v___x_1176_ = lean_array_fget_borrowed(v_as_1169_, v_k_1171_);
v_snd_1177_ = lean_ctor_get(v___x_1176_, 1);
v___x_1178_ = lean_nat_dec_lt(v_snd_1175_, v_snd_1177_);
if (v___x_1178_ == 0)
{
lean_object* v___x_1179_; lean_object* v___x_1180_; 
v___x_1179_ = lean_unsigned_to_nat(1u);
v___x_1180_ = lean_nat_add(v_k_1171_, v___x_1179_);
lean_dec(v_k_1171_);
v_k_1171_ = v___x_1180_;
goto _start;
}
else
{
lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; 
v___x_1182_ = lean_array_fswap(v_as_1169_, v_i_1170_, v_k_1171_);
v___x_1183_ = lean_unsigned_to_nat(1u);
v___x_1184_ = lean_nat_add(v_i_1170_, v___x_1183_);
lean_dec(v_i_1170_);
v___x_1185_ = lean_nat_add(v_k_1171_, v___x_1183_);
lean_dec(v_k_1171_);
v_as_1169_ = v___x_1182_;
v_i_1170_ = v___x_1184_;
v_k_1171_ = v___x_1185_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6_spec__11___redArg___boxed(lean_object* v_hi_1187_, lean_object* v_pivot_1188_, lean_object* v_as_1189_, lean_object* v_i_1190_, lean_object* v_k_1191_){
_start:
{
lean_object* v_res_1192_; 
v_res_1192_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6_spec__11___redArg(v_hi_1187_, v_pivot_1188_, v_as_1189_, v_i_1190_, v_k_1191_);
lean_dec_ref(v_pivot_1188_);
lean_dec(v_hi_1187_);
return v_res_1192_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg(lean_object* v_n_1193_, lean_object* v_as_1194_, lean_object* v_lo_1195_, lean_object* v_hi_1196_){
_start:
{
lean_object* v___y_1198_; uint8_t v___x_1208_; 
v___x_1208_ = lean_nat_dec_lt(v_lo_1195_, v_hi_1196_);
if (v___x_1208_ == 0)
{
lean_dec(v_lo_1195_);
return v_as_1194_;
}
else
{
lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v_mid_1211_; lean_object* v___y_1213_; lean_object* v___y_1219_; lean_object* v___x_1224_; lean_object* v___x_1225_; uint8_t v___x_1226_; 
v___x_1209_ = lean_nat_add(v_lo_1195_, v_hi_1196_);
v___x_1210_ = lean_unsigned_to_nat(1u);
v_mid_1211_ = lean_nat_shiftr(v___x_1209_, v___x_1210_);
lean_dec(v___x_1209_);
v___x_1224_ = lean_array_fget_borrowed(v_as_1194_, v_mid_1211_);
v___x_1225_ = lean_array_fget_borrowed(v_as_1194_, v_lo_1195_);
v___x_1226_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg___lam__0(v___x_1224_, v___x_1225_);
if (v___x_1226_ == 0)
{
v___y_1219_ = v_as_1194_;
goto v___jp_1218_;
}
else
{
lean_object* v___x_1227_; 
v___x_1227_ = lean_array_fswap(v_as_1194_, v_lo_1195_, v_mid_1211_);
v___y_1219_ = v___x_1227_;
goto v___jp_1218_;
}
v___jp_1212_:
{
lean_object* v___x_1214_; lean_object* v___x_1215_; uint8_t v___x_1216_; 
v___x_1214_ = lean_array_fget_borrowed(v___y_1213_, v_mid_1211_);
v___x_1215_ = lean_array_fget_borrowed(v___y_1213_, v_hi_1196_);
v___x_1216_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg___lam__0(v___x_1214_, v___x_1215_);
if (v___x_1216_ == 0)
{
lean_dec(v_mid_1211_);
v___y_1198_ = v___y_1213_;
goto v___jp_1197_;
}
else
{
lean_object* v___x_1217_; 
v___x_1217_ = lean_array_fswap(v___y_1213_, v_mid_1211_, v_hi_1196_);
lean_dec(v_mid_1211_);
v___y_1198_ = v___x_1217_;
goto v___jp_1197_;
}
}
v___jp_1218_:
{
lean_object* v___x_1220_; lean_object* v___x_1221_; uint8_t v___x_1222_; 
v___x_1220_ = lean_array_fget_borrowed(v___y_1219_, v_hi_1196_);
v___x_1221_ = lean_array_fget_borrowed(v___y_1219_, v_lo_1195_);
v___x_1222_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg___lam__0(v___x_1220_, v___x_1221_);
if (v___x_1222_ == 0)
{
v___y_1213_ = v___y_1219_;
goto v___jp_1212_;
}
else
{
lean_object* v___x_1223_; 
v___x_1223_ = lean_array_fswap(v___y_1219_, v_lo_1195_, v_hi_1196_);
v___y_1213_ = v___x_1223_;
goto v___jp_1212_;
}
}
}
v___jp_1197_:
{
lean_object* v_pivot_1199_; lean_object* v___x_1200_; lean_object* v_fst_1201_; lean_object* v_snd_1202_; uint8_t v___x_1203_; 
v_pivot_1199_ = lean_array_fget(v___y_1198_, v_hi_1196_);
lean_inc_n(v_lo_1195_, 2);
v___x_1200_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6_spec__11___redArg(v_hi_1196_, v_pivot_1199_, v___y_1198_, v_lo_1195_, v_lo_1195_);
lean_dec(v_pivot_1199_);
v_fst_1201_ = lean_ctor_get(v___x_1200_, 0);
lean_inc(v_fst_1201_);
v_snd_1202_ = lean_ctor_get(v___x_1200_, 1);
lean_inc(v_snd_1202_);
lean_dec_ref(v___x_1200_);
v___x_1203_ = lean_nat_dec_le(v_hi_1196_, v_fst_1201_);
if (v___x_1203_ == 0)
{
lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; 
v___x_1204_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg(v_n_1193_, v_snd_1202_, v_lo_1195_, v_fst_1201_);
v___x_1205_ = lean_unsigned_to_nat(1u);
v___x_1206_ = lean_nat_add(v_fst_1201_, v___x_1205_);
lean_dec(v_fst_1201_);
v_as_1194_ = v___x_1204_;
v_lo_1195_ = v___x_1206_;
goto _start;
}
else
{
lean_dec(v_fst_1201_);
lean_dec(v_lo_1195_);
return v_snd_1202_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg___boxed(lean_object* v_n_1228_, lean_object* v_as_1229_, lean_object* v_lo_1230_, lean_object* v_hi_1231_){
_start:
{
lean_object* v_res_1232_; 
v_res_1232_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg(v_n_1228_, v_as_1229_, v_lo_1230_, v_hi_1231_);
lean_dec(v_hi_1231_);
lean_dec(v_n_1228_);
return v_res_1232_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__7(lean_object* v_x_1233_, lean_object* v_x_1234_){
_start:
{
if (!lean_is_scalar(v_x_1234_))
{
lean_object* v_key_1235_; lean_object* v_value_1236_; lean_object* v_tail_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; 
v_key_1235_ = lean_ctor_get(v_x_1234_, 0);
v_value_1236_ = lean_ctor_get(v_x_1234_, 1);
v_tail_1237_ = lean_ctor_get(v_x_1234_, 2);
lean_inc(v_value_1236_);
lean_inc(v_key_1235_);
v___x_1238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1238_, 0, v_key_1235_);
lean_ctor_set(v___x_1238_, 1, v_value_1236_);
v___x_1239_ = lean_array_push(v_x_1233_, v___x_1238_);
v_x_1233_ = v___x_1239_;
v_x_1234_ = v_tail_1237_;
goto _start;
}
else
{
return v_x_1233_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__7___boxed(lean_object* v_x_1241_, lean_object* v_x_1242_){
_start:
{
lean_object* v_res_1243_; 
v_res_1243_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__7(v_x_1241_, v_x_1242_);
lean_dec(v_x_1242_);
return v_res_1243_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__8(lean_object* v_as_1244_, size_t v_i_1245_, size_t v_stop_1246_, lean_object* v_b_1247_){
_start:
{
uint8_t v___x_1248_; 
v___x_1248_ = lean_usize_dec_eq(v_i_1245_, v_stop_1246_);
if (v___x_1248_ == 0)
{
lean_object* v___x_1249_; lean_object* v___x_1250_; size_t v___x_1251_; size_t v___x_1252_; 
v___x_1249_ = lean_array_uget_borrowed(v_as_1244_, v_i_1245_);
v___x_1250_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__7(v_b_1247_, v___x_1249_);
v___x_1251_ = ((size_t)1ULL);
v___x_1252_ = lean_usize_add(v_i_1245_, v___x_1251_);
v_i_1245_ = v___x_1252_;
v_b_1247_ = v___x_1250_;
goto _start;
}
else
{
return v_b_1247_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__8___boxed(lean_object* v_as_1254_, lean_object* v_i_1255_, lean_object* v_stop_1256_, lean_object* v_b_1257_){
_start:
{
size_t v_i_boxed_1258_; size_t v_stop_boxed_1259_; lean_object* v_res_1260_; 
v_i_boxed_1258_ = lean_unbox_usize(v_i_1255_);
lean_dec(v_i_1255_);
v_stop_boxed_1259_ = lean_unbox_usize(v_stop_1256_);
lean_dec(v_stop_1256_);
v_res_1260_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__8(v_as_1254_, v_i_boxed_1258_, v_stop_boxed_1259_, v_b_1257_);
lean_dec_ref(v_as_1254_);
return v_res_1260_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__9(void){
_start:
{
lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; 
v___x_1279_ = lean_box(0);
v___x_1280_ = lean_unsigned_to_nat(16u);
v___x_1281_ = lean_mk_array(v___x_1280_, v___x_1279_);
return v___x_1281_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__10(void){
_start:
{
lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; 
v___x_1282_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__9, &l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__9_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__9);
v___x_1283_ = lean_unsigned_to_nat(0u);
v___x_1284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1284_, 0, v___x_1283_);
lean_ctor_set(v___x_1284_, 1, v___x_1282_);
return v___x_1284_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__11(void){
_start:
{
lean_object* v___x_1285_; lean_object* v___x_1286_; 
v___x_1285_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__10, &l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__10);
v___x_1286_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1286_, 0, v___x_1285_);
lean_ctor_set(v___x_1286_, 1, v___x_1285_);
lean_ctor_set(v___x_1286_, 2, v___x_1285_);
lean_ctor_set(v___x_1286_, 3, v___x_1285_);
return v___x_1286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(lean_object* v_k_1298_, lean_object* v_a_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_){
_start:
{
lean_object* v___f_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; 
v___f_1311_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__0));
v___x_1312_ = l_Lean_Meta_Tactic_BVDecide_bvNormalizeExt;
v___x_1313_ = l_Lean_Meta_Sym_Simp_SymSimpExtension_getTheorems___redArg(v___x_1312_, v_a_1309_);
if (lean_ptr_tag(v___x_1313_) == 0)
{
lean_object* v_config_1314_; lean_object* v_a_1315_; lean_object* v_maxSteps_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; uint8_t v___x_1319_; lean_object* v___f_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___f_1326_; lean_object* v___f_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v_target_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; 
v_config_1314_ = lean_ctor_get(v_a_1299_, 0);
v_a_1315_ = lean_ctor_get(v___x_1313_, 0);
lean_inc(v_a_1315_);
lean_dec_ref_known(v___x_1313_, 1);
v_maxSteps_1316_ = lean_ctor_get(v_config_1314_, 1);
v___x_1317_ = lean_unsigned_to_nat(2u);
lean_inc_n(v_maxSteps_1316_, 2);
v___x_1318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1318_, 0, v_maxSteps_1316_);
lean_ctor_set(v___x_1318_, 1, v___x_1317_);
v___x_1319_ = 1;
v___f_1320_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__5));
v___x_1321_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__6));
v___x_1322_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__8));
v___x_1323_ = lean_unsigned_to_nat(0u);
v___x_1324_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__11, &l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__11_once, _init_l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__11);
v___x_1325_ = lean_st_mk_ref(v___x_1324_);
lean_inc(v___x_1325_);
v___f_1326_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__6___boxed), 15, 3);
lean_closure_set(v___f_1326_, 0, v___x_1325_);
lean_closure_set(v___f_1326_, 1, v_a_1315_);
lean_closure_set(v___f_1326_, 2, v___x_1322_);
v___f_1327_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___lam__7___boxed), 13, 2);
lean_closure_set(v___f_1327_, 0, v___x_1321_);
lean_closure_set(v___f_1327_, 1, v___f_1326_);
v___x_1328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1328_, 0, v___f_1320_);
lean_ctor_set(v___x_1328_, 1, v___f_1327_);
v___x_1329_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1329_, 0, v_maxSteps_1316_);
lean_ctor_set_uint8(v___x_1329_, sizeof(void*)*1, v___x_1319_);
v___x_1330_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__14));
v___x_1331_ = lean_st_ref_get(v_a_1300_);
v_target_1332_ = lean_ctor_get(v___x_1331_, 2);
lean_inc_ref(v_target_1332_);
lean_dec(v___x_1331_);
v___x_1333_ = l_Lean_Meta_Tactic_BVDecide_Normalize_Target_mvarId(v_target_1332_);
lean_dec_ref(v_target_1332_);
v___x_1334_ = lean_apply_4(v_k_1298_, v___x_1330_, v___x_1329_, v___x_1328_, v___x_1318_);
v___x_1335_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__0___redArg(v___x_1333_, v___x_1334_, v_a_1299_, v_a_1300_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_, v_a_1308_, v_a_1309_);
if (lean_ptr_tag(v___x_1335_) == 0)
{
lean_object* v_a_1336_; lean_object* v___y_1338_; lean_object* v_toCold_1355_; lean_object* v_options_1356_; uint8_t v_hasTrace_1357_; 
v_a_1336_ = lean_ctor_get(v___x_1335_, 0);
v_toCold_1355_ = lean_ctor_get(v_a_1308_, 0);
v_options_1356_ = lean_ctor_get(v_toCold_1355_, 2);
v_hasTrace_1357_ = lean_ctor_get_uint8(v_options_1356_, sizeof(void*)*1);
if (v_hasTrace_1357_ == 0)
{
lean_dec(v___x_1325_);
return v___x_1335_;
}
else
{
lean_object* v_inheritedTraceOptions_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; uint8_t v___x_1361_; lean_object* v___y_1363_; lean_object* v___y_1364_; lean_object* v___y_1365_; lean_object* v_a_1366_; lean_object* v___y_1379_; lean_object* v___y_1380_; lean_object* v___y_1381_; lean_object* v_a_1382_; 
v_inheritedTraceOptions_1358_ = lean_ctor_get(v_toCold_1355_, 11);
v___x_1359_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2));
v___x_1360_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5);
v___x_1361_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1358_, v_options_1356_, v___x_1360_);
if (v___x_1361_ == 0)
{
lean_dec(v___x_1325_);
return v___x_1335_;
}
else
{
lean_object* v___x_1391_; lean_object* v___y_1393_; lean_object* v___y_1425_; lean_object* v___y_1426_; lean_object* v___y_1427_; lean_object* v___y_1428_; lean_object* v___y_1431_; lean_object* v___y_1432_; lean_object* v___y_1433_; lean_object* v___y_1434_; lean_object* v___y_1437_; lean_object* v_statistics_1443_; lean_object* v_size_1444_; lean_object* v_buckets_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; uint8_t v___x_1448_; 
lean_inc(v_a_1336_);
lean_dec_ref_known(v___x_1335_, 1);
v___x_1391_ = lean_st_ref_get(v___x_1325_);
lean_dec(v___x_1325_);
v_statistics_1443_ = lean_ctor_get(v___x_1391_, 3);
lean_inc_ref(v_statistics_1443_);
lean_dec(v___x_1391_);
v_size_1444_ = lean_ctor_get(v_statistics_1443_, 0);
lean_inc(v_size_1444_);
v_buckets_1445_ = lean_ctor_get(v_statistics_1443_, 1);
lean_inc_ref(v_buckets_1445_);
lean_dec_ref(v_statistics_1443_);
v___x_1446_ = lean_mk_empty_array_with_capacity(v_size_1444_);
lean_dec(v_size_1444_);
v___x_1447_ = lean_array_get_size(v_buckets_1445_);
v___x_1448_ = lean_nat_dec_lt(v___x_1323_, v___x_1447_);
if (v___x_1448_ == 0)
{
lean_dec_ref(v_buckets_1445_);
v___y_1437_ = v___x_1446_;
goto v___jp_1436_;
}
else
{
size_t v___x_1449_; size_t v___x_1450_; lean_object* v___x_1451_; 
v___x_1449_ = ((size_t)0ULL);
v___x_1450_ = lean_usize_of_nat(v___x_1447_);
v___x_1451_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__8(v_buckets_1445_, v___x_1449_, v___x_1450_, v___x_1446_);
lean_dec_ref(v_buckets_1445_);
v___y_1437_ = v___x_1451_;
goto v___jp_1436_;
}
v___jp_1392_:
{
lean_object* v___x_1394_; size_t v_sz_1395_; size_t v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v_a_1399_; lean_object* v___x_1400_; uint8_t v___x_1401_; 
v___x_1394_ = lean_box(0);
v_sz_1395_ = lean_array_size(v___y_1393_);
v___x_1396_ = ((size_t)0ULL);
v___x_1397_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg___closed__0));
v___x_1398_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__3___redArg(v_a_1309_);
v_a_1399_ = lean_ctor_get(v___x_1398_, 0);
lean_inc(v_a_1399_);
lean_dec_ref(v___x_1398_);
v___x_1400_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1401_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__4(v_options_1356_, v___x_1400_);
if (v___x_1401_ == 0)
{
lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1402_ = lean_io_mono_nanos_now();
v___x_1403_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2(v___y_1393_, v_sz_1395_, v___x_1396_, v___x_1394_, v_a_1299_, v_a_1300_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_, v_a_1308_, v_a_1309_);
lean_dec_ref(v___y_1393_);
if (lean_ptr_tag(v___x_1403_) == 0)
{
lean_object* v___x_1404_; 
lean_dec_ref_known(v___x_1403_, 1);
v___x_1404_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__15));
v___y_1363_ = v___x_1397_;
v___y_1364_ = v_a_1399_;
v___y_1365_ = v___x_1402_;
v_a_1366_ = v___x_1404_;
goto v___jp_1362_;
}
else
{
lean_object* v_a_1405_; lean_object* v___x_1407_; uint8_t v_isShared_1408_; uint8_t v_isSharedCheck_1412_; 
v_a_1405_ = lean_ctor_get(v___x_1403_, 0);
v_isSharedCheck_1412_ = !lean_is_exclusive(v___x_1403_);
if (v_isSharedCheck_1412_ == 0)
{
v___x_1407_ = v___x_1403_;
v_isShared_1408_ = v_isSharedCheck_1412_;
goto v_resetjp_1406_;
}
else
{
lean_inc(v_a_1405_);
lean_dec(v___x_1403_);
v___x_1407_ = lean_box(0);
v_isShared_1408_ = v_isSharedCheck_1412_;
goto v_resetjp_1406_;
}
v_resetjp_1406_:
{
lean_object* v___x_1410_; 
if (v_isShared_1408_ == 0)
{
lean_ctor_set_tag(v___x_1407_, 0);
v___x_1410_ = v___x_1407_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1411_; 
v_reuseFailAlloc_1411_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1411_, 0, v_a_1405_);
v___x_1410_ = v_reuseFailAlloc_1411_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
v___y_1363_ = v___x_1397_;
v___y_1364_ = v_a_1399_;
v___y_1365_ = v___x_1402_;
v_a_1366_ = v___x_1410_;
goto v___jp_1362_;
}
}
}
}
else
{
lean_object* v___x_1413_; lean_object* v___x_1414_; 
v___x_1413_ = lean_io_get_num_heartbeats();
v___x_1414_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2(v___y_1393_, v_sz_1395_, v___x_1396_, v___x_1394_, v_a_1299_, v_a_1300_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_, v_a_1308_, v_a_1309_);
lean_dec_ref(v___y_1393_);
if (lean_ptr_tag(v___x_1414_) == 0)
{
lean_object* v___x_1415_; 
lean_dec_ref_known(v___x_1414_, 1);
v___x_1415_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___closed__15));
v___y_1379_ = v___x_1397_;
v___y_1380_ = v_a_1399_;
v___y_1381_ = v___x_1413_;
v_a_1382_ = v___x_1415_;
goto v___jp_1378_;
}
else
{
lean_object* v_a_1416_; lean_object* v___x_1418_; uint8_t v_isShared_1419_; uint8_t v_isSharedCheck_1423_; 
v_a_1416_ = lean_ctor_get(v___x_1414_, 0);
v_isSharedCheck_1423_ = !lean_is_exclusive(v___x_1414_);
if (v_isSharedCheck_1423_ == 0)
{
v___x_1418_ = v___x_1414_;
v_isShared_1419_ = v_isSharedCheck_1423_;
goto v_resetjp_1417_;
}
else
{
lean_inc(v_a_1416_);
lean_dec(v___x_1414_);
v___x_1418_ = lean_box(0);
v_isShared_1419_ = v_isSharedCheck_1423_;
goto v_resetjp_1417_;
}
v_resetjp_1417_:
{
lean_object* v___x_1421_; 
if (v_isShared_1419_ == 0)
{
lean_ctor_set_tag(v___x_1418_, 0);
v___x_1421_ = v___x_1418_;
goto v_reusejp_1420_;
}
else
{
lean_object* v_reuseFailAlloc_1422_; 
v_reuseFailAlloc_1422_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1422_, 0, v_a_1416_);
v___x_1421_ = v_reuseFailAlloc_1422_;
goto v_reusejp_1420_;
}
v_reusejp_1420_:
{
v___y_1379_ = v___x_1397_;
v___y_1380_ = v_a_1399_;
v___y_1381_ = v___x_1413_;
v_a_1382_ = v___x_1421_;
goto v___jp_1378_;
}
}
}
}
}
v___jp_1424_:
{
lean_object* v___x_1429_; 
v___x_1429_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg(v___y_1425_, v___y_1427_, v___y_1426_, v___y_1428_);
lean_dec(v___y_1428_);
lean_dec(v___y_1425_);
v___y_1393_ = v___x_1429_;
goto v___jp_1392_;
}
v___jp_1430_:
{
uint8_t v___x_1435_; 
v___x_1435_ = lean_nat_dec_le(v___y_1434_, v___y_1432_);
if (v___x_1435_ == 0)
{
lean_dec(v___y_1432_);
lean_inc(v___y_1434_);
v___y_1425_ = v___y_1431_;
v___y_1426_ = v___y_1434_;
v___y_1427_ = v___y_1433_;
v___y_1428_ = v___y_1434_;
goto v___jp_1424_;
}
else
{
v___y_1425_ = v___y_1431_;
v___y_1426_ = v___y_1434_;
v___y_1427_ = v___y_1433_;
v___y_1428_ = v___y_1432_;
goto v___jp_1424_;
}
}
v___jp_1436_:
{
lean_object* v___x_1438_; uint8_t v___x_1439_; 
v___x_1438_ = lean_array_get_size(v___y_1437_);
v___x_1439_ = lean_nat_dec_eq(v___x_1438_, v___x_1323_);
if (v___x_1439_ == 0)
{
lean_object* v___x_1440_; lean_object* v___x_1441_; uint8_t v___x_1442_; 
v___x_1440_ = lean_unsigned_to_nat(1u);
v___x_1441_ = lean_nat_sub(v___x_1438_, v___x_1440_);
v___x_1442_ = lean_nat_dec_le(v___x_1323_, v___x_1441_);
if (v___x_1442_ == 0)
{
lean_inc(v___x_1441_);
v___y_1431_ = v___x_1438_;
v___y_1432_ = v___x_1441_;
v___y_1433_ = v___y_1437_;
v___y_1434_ = v___x_1441_;
goto v___jp_1430_;
}
else
{
v___y_1431_ = v___x_1438_;
v___y_1432_ = v___x_1441_;
v___y_1433_ = v___y_1437_;
v___y_1434_ = v___x_1323_;
goto v___jp_1430_;
}
}
else
{
v___y_1393_ = v___y_1437_;
goto v___jp_1392_;
}
}
}
v___jp_1362_:
{
lean_object* v___x_1367_; double v___x_1368_; double v___x_1369_; double v___x_1370_; double v___x_1371_; double v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; 
v___x_1367_ = lean_io_mono_nanos_now();
v___x_1368_ = lean_float_of_nat(v___y_1365_);
lean_dec(v___y_1365_);
v___x_1369_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1370_ = lean_float_div(v___x_1368_, v___x_1369_);
v___x_1371_ = lean_float_of_nat(v___x_1367_);
lean_dec(v___x_1367_);
v___x_1372_ = lean_float_div(v___x_1371_, v___x_1369_);
v___x_1373_ = lean_box_float(v___x_1370_);
v___x_1374_ = lean_box_float(v___x_1372_);
v___x_1375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1375_, 0, v___x_1373_);
lean_ctor_set(v___x_1375_, 1, v___x_1374_);
v___x_1376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1376_, 0, v_a_1366_);
lean_ctor_set(v___x_1376_, 1, v___x_1375_);
lean_inc_ref(v___y_1363_);
v___x_1377_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5(v___x_1359_, v___x_1319_, v___y_1363_, v_options_1356_, v___x_1361_, v___y_1364_, v___f_1311_, v___x_1376_, v_a_1299_, v_a_1300_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_, v_a_1308_, v_a_1309_);
v___y_1338_ = v___x_1377_;
goto v___jp_1337_;
}
v___jp_1378_:
{
lean_object* v___x_1383_; double v___x_1384_; double v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; 
v___x_1383_ = lean_io_get_num_heartbeats();
v___x_1384_ = lean_float_of_nat(v___y_1381_);
lean_dec(v___y_1381_);
v___x_1385_ = lean_float_of_nat(v___x_1383_);
lean_dec(v___x_1383_);
v___x_1386_ = lean_box_float(v___x_1384_);
v___x_1387_ = lean_box_float(v___x_1385_);
v___x_1388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1388_, 0, v___x_1386_);
lean_ctor_set(v___x_1388_, 1, v___x_1387_);
v___x_1389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1389_, 0, v_a_1382_);
lean_ctor_set(v___x_1389_, 1, v___x_1388_);
lean_inc_ref(v___y_1379_);
v___x_1390_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5(v___x_1359_, v___x_1319_, v___y_1379_, v_options_1356_, v___x_1361_, v___y_1380_, v___f_1311_, v___x_1389_, v_a_1299_, v_a_1300_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_, v_a_1308_, v_a_1309_);
v___y_1338_ = v___x_1390_;
goto v___jp_1337_;
}
}
v___jp_1337_:
{
if (lean_ptr_tag(v___y_1338_) == 0)
{
lean_object* v___x_1340_; uint8_t v_isShared_1341_; uint8_t v_isSharedCheck_1345_; 
v_isSharedCheck_1345_ = !lean_is_exclusive(v___y_1338_);
if (v_isSharedCheck_1345_ == 0)
{
lean_object* v_unused_1346_; 
v_unused_1346_ = lean_ctor_get(v___y_1338_, 0);
lean_dec(v_unused_1346_);
v___x_1340_ = v___y_1338_;
v_isShared_1341_ = v_isSharedCheck_1345_;
goto v_resetjp_1339_;
}
else
{
lean_dec(v___y_1338_);
v___x_1340_ = lean_box(0);
v_isShared_1341_ = v_isSharedCheck_1345_;
goto v_resetjp_1339_;
}
v_resetjp_1339_:
{
lean_object* v___x_1343_; 
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 0, v_a_1336_);
v___x_1343_ = v___x_1340_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1344_; 
v_reuseFailAlloc_1344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1344_, 0, v_a_1336_);
v___x_1343_ = v_reuseFailAlloc_1344_;
goto v_reusejp_1342_;
}
v_reusejp_1342_:
{
return v___x_1343_;
}
}
}
else
{
lean_object* v_a_1347_; lean_object* v___x_1349_; uint8_t v_isShared_1350_; uint8_t v_isSharedCheck_1354_; 
lean_dec(v_a_1336_);
v_a_1347_ = lean_ctor_get(v___y_1338_, 0);
v_isSharedCheck_1354_ = !lean_is_exclusive(v___y_1338_);
if (v_isSharedCheck_1354_ == 0)
{
v___x_1349_ = v___y_1338_;
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
else
{
lean_inc(v_a_1347_);
lean_dec(v___y_1338_);
v___x_1349_ = lean_box(0);
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
v_resetjp_1348_:
{
lean_object* v___x_1352_; 
if (v_isShared_1350_ == 0)
{
v___x_1352_ = v___x_1349_;
goto v_reusejp_1351_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v_a_1347_);
v___x_1352_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
return v___x_1352_;
}
}
}
}
}
else
{
lean_dec(v___x_1325_);
return v___x_1335_;
}
}
else
{
lean_object* v_a_1452_; lean_object* v___x_1454_; uint8_t v_isShared_1455_; uint8_t v_isSharedCheck_1459_; 
lean_dec_ref(v_k_1298_);
v_a_1452_ = lean_ctor_get(v___x_1313_, 0);
v_isSharedCheck_1459_ = !lean_is_exclusive(v___x_1313_);
if (v_isSharedCheck_1459_ == 0)
{
v___x_1454_ = v___x_1313_;
v_isShared_1455_ = v_isSharedCheck_1459_;
goto v_resetjp_1453_;
}
else
{
lean_inc(v_a_1452_);
lean_dec(v___x_1313_);
v___x_1454_ = lean_box(0);
v_isShared_1455_ = v_isSharedCheck_1459_;
goto v_resetjp_1453_;
}
v_resetjp_1453_:
{
lean_object* v___x_1457_; 
if (v_isShared_1455_ == 0)
{
v___x_1457_ = v___x_1454_;
goto v_reusejp_1456_;
}
else
{
lean_object* v_reuseFailAlloc_1458_; 
v_reuseFailAlloc_1458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1458_, 0, v_a_1452_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg___boxed(lean_object* v_k_1460_, lean_object* v_a_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_){
_start:
{
lean_object* v_res_1473_; 
v_res_1473_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v_k_1460_, v_a_1461_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_, v_a_1468_, v_a_1469_, v_a_1470_, v_a_1471_);
lean_dec(v_a_1471_);
lean_dec_ref(v_a_1470_);
lean_dec(v_a_1469_);
lean_dec_ref(v_a_1468_);
lean_dec(v_a_1467_);
lean_dec_ref(v_a_1466_);
lean_dec(v_a_1465_);
lean_dec_ref(v_a_1464_);
lean_dec(v_a_1463_);
lean_dec(v_a_1462_);
lean_dec_ref(v_a_1461_);
return v_res_1473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules(lean_object* v_00_u03b1_1474_, lean_object* v_k_1475_, lean_object* v_a_1476_, lean_object* v_a_1477_, lean_object* v_a_1478_, lean_object* v_a_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_){
_start:
{
lean_object* v___x_1488_; 
v___x_1488_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___redArg(v_k_1475_, v_a_1476_, v_a_1477_, v_a_1478_, v_a_1479_, v_a_1480_, v_a_1481_, v_a_1482_, v_a_1483_, v_a_1484_, v_a_1485_, v_a_1486_);
return v___x_1488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules___boxed(lean_object* v_00_u03b1_1489_, lean_object* v_k_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_){
_start:
{
lean_object* v_res_1503_; 
v_res_1503_ = l_Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules(v_00_u03b1_1489_, v_k_1490_, v_a_1491_, v_a_1492_, v_a_1493_, v_a_1494_, v_a_1495_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_, v_a_1500_, v_a_1501_);
lean_dec(v_a_1501_);
lean_dec_ref(v_a_1500_);
lean_dec(v_a_1499_);
lean_dec_ref(v_a_1498_);
lean_dec(v_a_1497_);
lean_dec_ref(v_a_1496_);
lean_dec(v_a_1495_);
lean_dec_ref(v_a_1494_);
lean_dec(v_a_1493_);
lean_dec(v_a_1492_);
lean_dec_ref(v_a_1491_);
return v_res_1503_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1(lean_object* v_cls_1504_, lean_object* v_msg_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_){
_start:
{
lean_object* v___x_1518_; 
v___x_1518_ = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg(v_cls_1504_, v_msg_1505_, v___y_1513_, v___y_1514_, v___y_1515_, v___y_1516_);
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___boxed(lean_object* v_cls_1519_, lean_object* v_msg_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_){
_start:
{
lean_object* v_res_1533_; 
v_res_1533_ = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1(v_cls_1519_, v_msg_1520_, v___y_1521_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_);
lean_dec(v___y_1531_);
lean_dec_ref(v___y_1530_);
lean_dec(v___y_1529_);
lean_dec_ref(v___y_1528_);
lean_dec(v___y_1527_);
lean_dec_ref(v___y_1526_);
lean_dec(v___y_1525_);
lean_dec_ref(v___y_1524_);
lean_dec(v___y_1523_);
lean_dec(v___y_1522_);
lean_dec_ref(v___y_1521_);
return v_res_1533_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7(lean_object* v_00_u03b1_1534_, lean_object* v_x_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_){
_start:
{
lean_object* v___x_1548_; 
v___x_1548_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___redArg(v_x_1535_);
return v___x_1548_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7___boxed(lean_object* v_00_u03b1_1549_, lean_object* v_x_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_){
_start:
{
lean_object* v_res_1563_; 
v_res_1563_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__7(v_00_u03b1_1549_, v_x_1550_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_);
lean_dec(v___y_1561_);
lean_dec_ref(v___y_1560_);
lean_dec(v___y_1559_);
lean_dec_ref(v___y_1558_);
lean_dec(v___y_1557_);
lean_dec_ref(v___y_1556_);
lean_dec(v___y_1555_);
lean_dec_ref(v___y_1554_);
lean_dec(v___y_1553_);
lean_dec(v___y_1552_);
lean_dec_ref(v___y_1551_);
return v_res_1563_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6(lean_object* v_n_1564_, lean_object* v_as_1565_, lean_object* v_lo_1566_, lean_object* v_hi_1567_, lean_object* v_w_1568_, lean_object* v_hlo_1569_, lean_object* v_hhi_1570_){
_start:
{
lean_object* v___x_1571_; 
v___x_1571_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___redArg(v_n_1564_, v_as_1565_, v_lo_1566_, v_hi_1567_);
return v___x_1571_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6___boxed(lean_object* v_n_1572_, lean_object* v_as_1573_, lean_object* v_lo_1574_, lean_object* v_hi_1575_, lean_object* v_w_1576_, lean_object* v_hlo_1577_, lean_object* v_hhi_1578_){
_start:
{
lean_object* v_res_1579_; 
v_res_1579_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6(v_n_1572_, v_as_1573_, v_lo_1574_, v_hi_1575_, v_w_1576_, v_hlo_1577_, v_hhi_1578_);
lean_dec(v_hi_1575_);
lean_dec(v_n_1572_);
return v_res_1579_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6(lean_object* v_oldTraces_1580_, lean_object* v_data_1581_, lean_object* v_ref_1582_, lean_object* v_msg_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_){
_start:
{
lean_object* v___x_1596_; 
v___x_1596_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___redArg(v_oldTraces_1580_, v_data_1581_, v_ref_1582_, v_msg_1583_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_);
return v___x_1596_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6___boxed(lean_object* v_oldTraces_1597_, lean_object* v_data_1598_, lean_object* v_ref_1599_, lean_object* v_msg_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_){
_start:
{
lean_object* v_res_1613_; 
v_res_1613_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__5_spec__6(v_oldTraces_1597_, v_data_1598_, v_ref_1599_, v_msg_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_);
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
lean_dec(v___y_1609_);
lean_dec_ref(v___y_1608_);
lean_dec(v___y_1607_);
lean_dec_ref(v___y_1606_);
lean_dec(v___y_1605_);
lean_dec_ref(v___y_1604_);
lean_dec(v___y_1603_);
lean_dec(v___y_1602_);
lean_dec_ref(v___y_1601_);
return v_res_1613_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6_spec__11(lean_object* v_n_1614_, lean_object* v_lo_1615_, lean_object* v_hi_1616_, lean_object* v_hhi_1617_, lean_object* v_pivot_1618_, lean_object* v_as_1619_, lean_object* v_i_1620_, lean_object* v_k_1621_, lean_object* v_ilo_1622_, lean_object* v_ik_1623_, lean_object* v_w_1624_){
_start:
{
lean_object* v___x_1625_; 
v___x_1625_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6_spec__11___redArg(v_hi_1616_, v_pivot_1618_, v_as_1619_, v_i_1620_, v_k_1621_);
return v___x_1625_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6_spec__11___boxed(lean_object* v_n_1626_, lean_object* v_lo_1627_, lean_object* v_hi_1628_, lean_object* v_hhi_1629_, lean_object* v_pivot_1630_, lean_object* v_as_1631_, lean_object* v_i_1632_, lean_object* v_k_1633_, lean_object* v_ilo_1634_, lean_object* v_ik_1635_, lean_object* v_w_1636_){
_start:
{
lean_object* v_res_1637_; 
v_res_1637_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__6_spec__11(v_n_1626_, v_lo_1627_, v_hi_1628_, v_hhi_1629_, v_pivot_1630_, v_as_1631_, v_i_1632_, v_k_1633_, v_ilo_1634_, v_ik_1635_, v_w_1636_);
lean_dec_ref(v_pivot_1630_);
lean_dec(v_hi_1628_);
lean_dec(v_lo_1627_);
lean_dec(v_n_1626_);
return v_res_1637_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__0(lean_object* v_snd_1638_, lean_object* v_a_1639_, lean_object* v___x_1640_, lean_object* v_____r_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_){
_start:
{
lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; 
v___x_1654_ = lean_array_push(v_snd_1638_, v_a_1639_);
v___x_1655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1655_, 0, v___x_1640_);
lean_ctor_set(v___x_1655_, 1, v___x_1654_);
v___x_1656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1656_, 0, v___x_1655_);
v___x_1657_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1657_, 0, v___x_1656_);
return v___x_1657_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__0___boxed(lean_object* v_snd_1658_, lean_object* v_a_1659_, lean_object* v___x_1660_, lean_object* v_____r_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_){
_start:
{
lean_object* v_res_1674_; 
v_res_1674_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__0(v_snd_1658_, v_a_1659_, v___x_1660_, v_____r_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_);
lean_dec(v___y_1672_);
lean_dec_ref(v___y_1671_);
lean_dec(v___y_1670_);
lean_dec_ref(v___y_1669_);
lean_dec(v___y_1668_);
lean_dec_ref(v___y_1667_);
lean_dec(v___y_1666_);
lean_dec_ref(v___y_1665_);
lean_dec(v___y_1664_);
lean_dec(v___y_1663_);
lean_dec_ref(v___y_1662_);
return v_res_1674_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__1(uint8_t v___x_1675_, lean_object* v___f_1676_, lean_object* v_____r_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_){
_start:
{
lean_object* v___x_1690_; lean_object* v_caches_1691_; lean_object* v_typeAnalysis_1692_; lean_object* v_target_1693_; lean_object* v_hypotheses_1694_; lean_object* v_eprBvProblem_1695_; lean_object* v___x_1697_; uint8_t v_isShared_1698_; uint8_t v_isSharedCheck_1705_; 
v___x_1690_ = lean_st_ref_take(v___y_1679_);
v_caches_1691_ = lean_ctor_get(v___x_1690_, 0);
v_typeAnalysis_1692_ = lean_ctor_get(v___x_1690_, 1);
v_target_1693_ = lean_ctor_get(v___x_1690_, 2);
v_hypotheses_1694_ = lean_ctor_get(v___x_1690_, 3);
v_eprBvProblem_1695_ = lean_ctor_get(v___x_1690_, 4);
v_isSharedCheck_1705_ = !lean_is_exclusive(v___x_1690_);
if (v_isSharedCheck_1705_ == 0)
{
v___x_1697_ = v___x_1690_;
v_isShared_1698_ = v_isSharedCheck_1705_;
goto v_resetjp_1696_;
}
else
{
lean_inc(v_eprBvProblem_1695_);
lean_inc(v_hypotheses_1694_);
lean_inc(v_target_1693_);
lean_inc(v_typeAnalysis_1692_);
lean_inc(v_caches_1691_);
lean_dec(v___x_1690_);
v___x_1697_ = lean_box(0);
v_isShared_1698_ = v_isSharedCheck_1705_;
goto v_resetjp_1696_;
}
v_resetjp_1696_:
{
lean_object* v___x_1699_; lean_object* v___x_1701_; 
v___x_1699_ = lean_box(0);
if (v_isShared_1698_ == 0)
{
v___x_1701_ = v___x_1697_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1704_; 
v_reuseFailAlloc_1704_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1704_, 0, v_caches_1691_);
lean_ctor_set(v_reuseFailAlloc_1704_, 1, v_typeAnalysis_1692_);
lean_ctor_set(v_reuseFailAlloc_1704_, 2, v_target_1693_);
lean_ctor_set(v_reuseFailAlloc_1704_, 3, v_hypotheses_1694_);
lean_ctor_set(v_reuseFailAlloc_1704_, 4, v_eprBvProblem_1695_);
v___x_1701_ = v_reuseFailAlloc_1704_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
lean_object* v___x_1702_; lean_object* v___x_1703_; 
lean_ctor_set_uint8(v___x_1701_, sizeof(void*)*5, v___x_1675_);
v___x_1702_ = lean_st_ref_put(v___y_1679_, v___x_1701_);
lean_inc(v___y_1688_);
lean_inc_ref(v___y_1687_);
lean_inc(v___y_1686_);
lean_inc_ref(v___y_1685_);
lean_inc(v___y_1684_);
lean_inc_ref(v___y_1683_);
lean_inc(v___y_1682_);
lean_inc_ref(v___y_1681_);
lean_inc(v___y_1680_);
lean_inc(v___y_1679_);
lean_inc_ref(v___y_1678_);
v___x_1703_ = lean_apply_13(v___f_1676_, v___x_1699_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, lean_box(0));
return v___x_1703_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__1___boxed(lean_object* v___x_1706_, lean_object* v___f_1707_, lean_object* v_____r_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_){
_start:
{
uint8_t v___x_19792__boxed_1721_; lean_object* v_res_1722_; 
v___x_19792__boxed_1721_ = lean_unbox(v___x_1706_);
v_res_1722_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__1(v___x_19792__boxed_1721_, v___f_1707_, v_____r_1708_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_);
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
return v_res_1722_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_1724_; lean_object* v___x_1725_; 
v___x_1724_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__0));
v___x_1725_ = l_Lean_stringToMessageData(v___x_1724_);
return v___x_1725_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg(lean_object* v_upperBound_1726_, lean_object* v___x_1727_, lean_object* v_dsimpMethods_1728_, lean_object* v_dsimpConfig_1729_, lean_object* v_simpMethods_1730_, lean_object* v_simpConfig_1731_, lean_object* v_a_1732_, lean_object* v_b_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_){
_start:
{
lean_object* v___y_1747_; uint8_t v___x_1769_; 
v___x_1769_ = lean_nat_dec_lt(v_a_1732_, v_upperBound_1726_);
if (v___x_1769_ == 0)
{
lean_object* v___x_1770_; 
lean_dec(v_a_1732_);
lean_dec_ref(v_simpConfig_1731_);
lean_dec_ref(v_simpMethods_1730_);
lean_dec_ref(v_dsimpConfig_1729_);
lean_dec_ref(v_dsimpMethods_1728_);
v___x_1770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1770_, 0, v_b_1733_);
return v___x_1770_;
}
else
{
lean_object* v_snd_1771_; lean_object* v___x_1773_; uint8_t v_isShared_1774_; uint8_t v_isSharedCheck_1855_; 
v_snd_1771_ = lean_ctor_get(v_b_1733_, 1);
v_isSharedCheck_1855_ = !lean_is_exclusive(v_b_1733_);
if (v_isSharedCheck_1855_ == 0)
{
lean_object* v_unused_1856_; 
v_unused_1856_ = lean_ctor_get(v_b_1733_, 0);
lean_dec(v_unused_1856_);
v___x_1773_ = v_b_1733_;
v_isShared_1774_ = v_isSharedCheck_1855_;
goto v_resetjp_1772_;
}
else
{
lean_inc(v_snd_1771_);
lean_dec(v_b_1733_);
v___x_1773_ = lean_box(0);
v_isShared_1774_ = v_isSharedCheck_1855_;
goto v_resetjp_1772_;
}
v_resetjp_1772_:
{
lean_object* v___x_1775_; lean_object* v___x_1776_; uint8_t v___x_1777_; lean_object* v___x_1778_; 
v___x_1775_ = lean_box(0);
v___x_1776_ = lean_array_fget_borrowed(v___x_1727_, v_a_1732_);
v___x_1777_ = 0;
lean_inc(v___x_1776_);
lean_inc_ref(v_dsimpConfig_1729_);
lean_inc_ref(v_dsimpMethods_1728_);
v___x_1778_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_dsimpHyp___redArg(v___x_1777_, v_dsimpMethods_1728_, v_dsimpConfig_1729_, v___x_1776_, v___y_1735_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_);
if (lean_ptr_tag(v___x_1778_) == 0)
{
lean_object* v_a_1779_; uint8_t v___x_1780_; lean_object* v___x_1781_; 
v_a_1779_ = lean_ctor_get(v___x_1778_, 0);
lean_inc(v_a_1779_);
lean_dec_ref_known(v___x_1778_, 1);
v___x_1780_ = 0;
lean_inc_ref(v_simpConfig_1731_);
lean_inc_ref(v_simpMethods_1730_);
v___x_1781_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_simpHyp___redArg(v___x_1780_, v_simpMethods_1730_, v_simpConfig_1731_, v_a_1779_, v___y_1735_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_);
if (lean_ptr_tag(v___x_1781_) == 0)
{
lean_object* v_a_1782_; lean_object* v_type_1783_; lean_object* v_value_1784_; uint8_t v___x_1785_; 
v_a_1782_ = lean_ctor_get(v___x_1781_, 0);
lean_inc(v_a_1782_);
lean_dec_ref_known(v___x_1781_, 1);
v_type_1783_ = lean_ctor_get(v_a_1782_, 1);
v_value_1784_ = lean_ctor_get(v_a_1782_, 2);
v___x_1785_ = l_Lean_Expr_isFalse(v_type_1783_);
if (v___x_1785_ == 0)
{
lean_object* v_type_1786_; lean_object* v___f_1787_; uint8_t v___x_1788_; 
lean_del_object(v___x_1773_);
v_type_1786_ = lean_ctor_get(v___x_1776_, 1);
lean_inc(v_a_1782_);
lean_inc(v_snd_1771_);
v___f_1787_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__0___boxed), 16, 3);
lean_closure_set(v___f_1787_, 0, v_snd_1771_);
lean_closure_set(v___f_1787_, 1, v_a_1782_);
lean_closure_set(v___f_1787_, 2, v___x_1775_);
v___x_1788_ = lean_expr_eqv(v_type_1786_, v_type_1783_);
if (v___x_1788_ == 0)
{
lean_object* v_toCold_1789_; lean_object* v_options_1790_; lean_object* v_inheritedTraceOptions_1791_; uint8_t v_hasTrace_1792_; 
lean_inc_ref(v_type_1783_);
lean_dec(v_a_1782_);
lean_dec(v_snd_1771_);
v_toCold_1789_ = lean_ctor_get(v___y_1743_, 0);
v_options_1790_ = lean_ctor_get(v_toCold_1789_, 2);
v_inheritedTraceOptions_1791_ = lean_ctor_get(v_toCold_1789_, 11);
v_hasTrace_1792_ = lean_ctor_get_uint8(v_options_1790_, sizeof(void*)*1);
if (v_hasTrace_1792_ == 0)
{
lean_dec_ref(v_type_1783_);
goto v___jp_1793_;
}
else
{
lean_object* v___x_1796_; lean_object* v___x_1797_; uint8_t v___x_1798_; 
v___x_1796_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__2));
v___x_1797_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__2___closed__5);
v___x_1798_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1791_, v_options_1790_, v___x_1797_);
if (v___x_1798_ == 0)
{
lean_dec_ref(v_type_1783_);
goto v___jp_1793_;
}
else
{
lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; 
lean_inc_ref(v_type_1786_);
v___x_1799_ = l_Lean_MessageData_ofExpr(v_type_1786_);
v___x_1800_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___closed__1);
v___x_1801_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1801_, 0, v___x_1799_);
lean_ctor_set(v___x_1801_, 1, v___x_1800_);
v___x_1802_ = l_Lean_MessageData_ofExpr(v_type_1783_);
v___x_1803_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1803_, 0, v___x_1801_);
lean_ctor_set(v___x_1803_, 1, v___x_1802_);
v___x_1804_ = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_Normalize_withRewriteRules_spec__1___redArg(v___x_1796_, v___x_1803_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_);
if (lean_ptr_tag(v___x_1804_) == 0)
{
lean_object* v_a_1805_; lean_object* v___x_1806_; 
v_a_1805_ = lean_ctor_get(v___x_1804_, 0);
lean_inc(v_a_1805_);
lean_dec_ref_known(v___x_1804_, 1);
v___x_1806_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__1(v___x_1769_, v___f_1787_, v_a_1805_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_);
v___y_1747_ = v___x_1806_;
goto v___jp_1746_;
}
else
{
lean_object* v_a_1807_; lean_object* v___x_1809_; uint8_t v_isShared_1810_; uint8_t v_isSharedCheck_1814_; 
lean_dec_ref(v___f_1787_);
lean_dec(v_a_1732_);
lean_dec_ref(v_simpConfig_1731_);
lean_dec_ref(v_simpMethods_1730_);
lean_dec_ref(v_dsimpConfig_1729_);
lean_dec_ref(v_dsimpMethods_1728_);
v_a_1807_ = lean_ctor_get(v___x_1804_, 0);
v_isSharedCheck_1814_ = !lean_is_exclusive(v___x_1804_);
if (v_isSharedCheck_1814_ == 0)
{
v___x_1809_ = v___x_1804_;
v_isShared_1810_ = v_isSharedCheck_1814_;
goto v_resetjp_1808_;
}
else
{
lean_inc(v_a_1807_);
lean_dec(v___x_1804_);
v___x_1809_ = lean_box(0);
v_isShared_1810_ = v_isSharedCheck_1814_;
goto v_resetjp_1808_;
}
v_resetjp_1808_:
{
lean_object* v___x_1812_; 
if (v_isShared_1810_ == 0)
{
v___x_1812_ = v___x_1809_;
goto v_reusejp_1811_;
}
else
{
lean_object* v_reuseFailAlloc_1813_; 
v_reuseFailAlloc_1813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1813_, 0, v_a_1807_);
v___x_1812_ = v_reuseFailAlloc_1813_;
goto v_reusejp_1811_;
}
v_reusejp_1811_:
{
return v___x_1812_;
}
}
}
}
}
v___jp_1793_:
{
lean_object* v___x_1794_; lean_object* v___x_1795_; 
v___x_1794_ = lean_box(0);
v___x_1795_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__1(v___x_1769_, v___f_1787_, v___x_1794_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_);
v___y_1747_ = v___x_1795_;
goto v___jp_1746_;
}
}
else
{
lean_object* v___x_1815_; lean_object* v___x_1816_; 
lean_dec_ref(v___f_1787_);
v___x_1815_ = lean_box(0);
v___x_1816_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___lam__0(v_snd_1771_, v_a_1782_, v___x_1775_, v___x_1815_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_);
v___y_1747_ = v___x_1816_;
goto v___jp_1746_;
}
}
else
{
lean_object* v___x_1817_; 
lean_inc_ref(v_value_1784_);
lean_dec(v_a_1782_);
lean_dec(v_a_1732_);
lean_dec_ref(v_simpConfig_1731_);
lean_dec_ref(v_simpMethods_1730_);
lean_dec_ref(v_dsimpConfig_1729_);
lean_dec_ref(v_dsimpMethods_1728_);
v___x_1817_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessM_closeTarget___redArg(v_value_1784_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_);
if (lean_ptr_tag(v___x_1817_) == 0)
{
lean_object* v___x_1819_; uint8_t v_isShared_1820_; uint8_t v_isSharedCheck_1829_; 
v_isSharedCheck_1829_ = !lean_is_exclusive(v___x_1817_);
if (v_isSharedCheck_1829_ == 0)
{
lean_object* v_unused_1830_; 
v_unused_1830_ = lean_ctor_get(v___x_1817_, 0);
lean_dec(v_unused_1830_);
v___x_1819_ = v___x_1817_;
v_isShared_1820_ = v_isSharedCheck_1829_;
goto v_resetjp_1818_;
}
else
{
lean_dec(v___x_1817_);
v___x_1819_ = lean_box(0);
v_isShared_1820_ = v_isSharedCheck_1829_;
goto v_resetjp_1818_;
}
v_resetjp_1818_:
{
lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1824_; 
v___x_1821_ = lean_box(v___x_1769_);
v___x_1822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1822_, 0, v___x_1821_);
if (v_isShared_1774_ == 0)
{
lean_ctor_set(v___x_1773_, 0, v___x_1822_);
v___x_1824_ = v___x_1773_;
goto v_reusejp_1823_;
}
else
{
lean_object* v_reuseFailAlloc_1828_; 
v_reuseFailAlloc_1828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1828_, 0, v___x_1822_);
lean_ctor_set(v_reuseFailAlloc_1828_, 1, v_snd_1771_);
v___x_1824_ = v_reuseFailAlloc_1828_;
goto v_reusejp_1823_;
}
v_reusejp_1823_:
{
lean_object* v___x_1826_; 
if (v_isShared_1820_ == 0)
{
lean_ctor_set(v___x_1819_, 0, v___x_1824_);
v___x_1826_ = v___x_1819_;
goto v_reusejp_1825_;
}
else
{
lean_object* v_reuseFailAlloc_1827_; 
v_reuseFailAlloc_1827_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1827_, 0, v___x_1824_);
v___x_1826_ = v_reuseFailAlloc_1827_;
goto v_reusejp_1825_;
}
v_reusejp_1825_:
{
return v___x_1826_;
}
}
}
}
else
{
lean_object* v_a_1831_; lean_object* v___x_1833_; uint8_t v_isShared_1834_; uint8_t v_isSharedCheck_1838_; 
lean_del_object(v___x_1773_);
lean_dec(v_snd_1771_);
v_a_1831_ = lean_ctor_get(v___x_1817_, 0);
v_isSharedCheck_1838_ = !lean_is_exclusive(v___x_1817_);
if (v_isSharedCheck_1838_ == 0)
{
v___x_1833_ = v___x_1817_;
v_isShared_1834_ = v_isSharedCheck_1838_;
goto v_resetjp_1832_;
}
else
{
lean_inc(v_a_1831_);
lean_dec(v___x_1817_);
v___x_1833_ = lean_box(0);
v_isShared_1834_ = v_isSharedCheck_1838_;
goto v_resetjp_1832_;
}
v_resetjp_1832_:
{
lean_object* v___x_1836_; 
if (v_isShared_1834_ == 0)
{
v___x_1836_ = v___x_1833_;
goto v_reusejp_1835_;
}
else
{
lean_object* v_reuseFailAlloc_1837_; 
v_reuseFailAlloc_1837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1837_, 0, v_a_1831_);
v___x_1836_ = v_reuseFailAlloc_1837_;
goto v_reusejp_1835_;
}
v_reusejp_1835_:
{
return v___x_1836_;
}
}
}
}
}
else
{
lean_object* v_a_1839_; lean_object* v___x_1841_; uint8_t v_isShared_1842_; uint8_t v_isSharedCheck_1846_; 
lean_del_object(v___x_1773_);
lean_dec(v_snd_1771_);
lean_dec(v_a_1732_);
lean_dec_ref(v_simpConfig_1731_);
lean_dec_ref(v_simpMethods_1730_);
lean_dec_ref(v_dsimpConfig_1729_);
lean_dec_ref(v_dsimpMethods_1728_);
v_a_1839_ = lean_ctor_get(v___x_1781_, 0);
v_isSharedCheck_1846_ = !lean_is_exclusive(v___x_1781_);
if (v_isSharedCheck_1846_ == 0)
{
v___x_1841_ = v___x_1781_;
v_isShared_1842_ = v_isSharedCheck_1846_;
goto v_resetjp_1840_;
}
else
{
lean_inc(v_a_1839_);
lean_dec(v___x_1781_);
v___x_1841_ = lean_box(0);
v_isShared_1842_ = v_isSharedCheck_1846_;
goto v_resetjp_1840_;
}
v_resetjp_1840_:
{
lean_object* v___x_1844_; 
if (v_isShared_1842_ == 0)
{
v___x_1844_ = v___x_1841_;
goto v_reusejp_1843_;
}
else
{
lean_object* v_reuseFailAlloc_1845_; 
v_reuseFailAlloc_1845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1845_, 0, v_a_1839_);
v___x_1844_ = v_reuseFailAlloc_1845_;
goto v_reusejp_1843_;
}
v_reusejp_1843_:
{
return v___x_1844_;
}
}
}
}
else
{
lean_object* v_a_1847_; lean_object* v___x_1849_; uint8_t v_isShared_1850_; uint8_t v_isSharedCheck_1854_; 
lean_del_object(v___x_1773_);
lean_dec(v_snd_1771_);
lean_dec(v_a_1732_);
lean_dec_ref(v_simpConfig_1731_);
lean_dec_ref(v_simpMethods_1730_);
lean_dec_ref(v_dsimpConfig_1729_);
lean_dec_ref(v_dsimpMethods_1728_);
v_a_1847_ = lean_ctor_get(v___x_1778_, 0);
v_isSharedCheck_1854_ = !lean_is_exclusive(v___x_1778_);
if (v_isSharedCheck_1854_ == 0)
{
v___x_1849_ = v___x_1778_;
v_isShared_1850_ = v_isSharedCheck_1854_;
goto v_resetjp_1848_;
}
else
{
lean_inc(v_a_1847_);
lean_dec(v___x_1778_);
v___x_1849_ = lean_box(0);
v_isShared_1850_ = v_isSharedCheck_1854_;
goto v_resetjp_1848_;
}
v_resetjp_1848_:
{
lean_object* v___x_1852_; 
if (v_isShared_1850_ == 0)
{
v___x_1852_ = v___x_1849_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1853_; 
v_reuseFailAlloc_1853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1853_, 0, v_a_1847_);
v___x_1852_ = v_reuseFailAlloc_1853_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
return v___x_1852_;
}
}
}
}
}
v___jp_1746_:
{
if (lean_ptr_tag(v___y_1747_) == 0)
{
lean_object* v_a_1748_; lean_object* v___x_1750_; uint8_t v_isShared_1751_; uint8_t v_isSharedCheck_1760_; 
v_a_1748_ = lean_ctor_get(v___y_1747_, 0);
v_isSharedCheck_1760_ = !lean_is_exclusive(v___y_1747_);
if (v_isSharedCheck_1760_ == 0)
{
v___x_1750_ = v___y_1747_;
v_isShared_1751_ = v_isSharedCheck_1760_;
goto v_resetjp_1749_;
}
else
{
lean_inc(v_a_1748_);
lean_dec(v___y_1747_);
v___x_1750_ = lean_box(0);
v_isShared_1751_ = v_isSharedCheck_1760_;
goto v_resetjp_1749_;
}
v_resetjp_1749_:
{
if (lean_obj_tag(v_a_1748_) == 0)
{
lean_object* v_a_1752_; lean_object* v___x_1754_; 
lean_dec(v_a_1732_);
lean_dec_ref(v_simpConfig_1731_);
lean_dec_ref(v_simpMethods_1730_);
lean_dec_ref(v_dsimpConfig_1729_);
lean_dec_ref(v_dsimpMethods_1728_);
v_a_1752_ = lean_ctor_get(v_a_1748_, 0);
lean_inc(v_a_1752_);
lean_dec_ref_known(v_a_1748_, 1);
if (v_isShared_1751_ == 0)
{
lean_ctor_set(v___x_1750_, 0, v_a_1752_);
v___x_1754_ = v___x_1750_;
goto v_reusejp_1753_;
}
else
{
lean_object* v_reuseFailAlloc_1755_; 
v_reuseFailAlloc_1755_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1755_, 0, v_a_1752_);
v___x_1754_ = v_reuseFailAlloc_1755_;
goto v_reusejp_1753_;
}
v_reusejp_1753_:
{
return v___x_1754_;
}
}
else
{
lean_object* v_a_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; 
lean_del_object(v___x_1750_);
v_a_1756_ = lean_ctor_get(v_a_1748_, 0);
lean_inc(v_a_1756_);
lean_dec_ref_known(v_a_1748_, 1);
v___x_1757_ = lean_unsigned_to_nat(1u);
v___x_1758_ = lean_nat_add(v_a_1732_, v___x_1757_);
lean_dec(v_a_1732_);
v_a_1732_ = v___x_1758_;
v_b_1733_ = v_a_1756_;
goto _start;
}
}
}
else
{
lean_object* v_a_1761_; lean_object* v___x_1763_; uint8_t v_isShared_1764_; uint8_t v_isSharedCheck_1768_; 
lean_dec(v_a_1732_);
lean_dec_ref(v_simpConfig_1731_);
lean_dec_ref(v_simpMethods_1730_);
lean_dec_ref(v_dsimpConfig_1729_);
lean_dec_ref(v_dsimpMethods_1728_);
v_a_1761_ = lean_ctor_get(v___y_1747_, 0);
v_isSharedCheck_1768_ = !lean_is_exclusive(v___y_1747_);
if (v_isSharedCheck_1768_ == 0)
{
v___x_1763_ = v___y_1747_;
v_isShared_1764_ = v_isSharedCheck_1768_;
goto v_resetjp_1762_;
}
else
{
lean_inc(v_a_1761_);
lean_dec(v___y_1747_);
v___x_1763_ = lean_box(0);
v_isShared_1764_ = v_isSharedCheck_1768_;
goto v_resetjp_1762_;
}
v_resetjp_1762_:
{
lean_object* v___x_1766_; 
if (v_isShared_1764_ == 0)
{
v___x_1766_ = v___x_1763_;
goto v_reusejp_1765_;
}
else
{
lean_object* v_reuseFailAlloc_1767_; 
v_reuseFailAlloc_1767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1767_, 0, v_a_1761_);
v___x_1766_ = v_reuseFailAlloc_1767_;
goto v_reusejp_1765_;
}
v_reusejp_1765_:
{
return v___x_1766_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_upperBound_1857_ = _args[0];
lean_object* v___x_1858_ = _args[1];
lean_object* v_dsimpMethods_1859_ = _args[2];
lean_object* v_dsimpConfig_1860_ = _args[3];
lean_object* v_simpMethods_1861_ = _args[4];
lean_object* v_simpConfig_1862_ = _args[5];
lean_object* v_a_1863_ = _args[6];
lean_object* v_b_1864_ = _args[7];
lean_object* v___y_1865_ = _args[8];
lean_object* v___y_1866_ = _args[9];
lean_object* v___y_1867_ = _args[10];
lean_object* v___y_1868_ = _args[11];
lean_object* v___y_1869_ = _args[12];
lean_object* v___y_1870_ = _args[13];
lean_object* v___y_1871_ = _args[14];
lean_object* v___y_1872_ = _args[15];
lean_object* v___y_1873_ = _args[16];
lean_object* v___y_1874_ = _args[17];
lean_object* v___y_1875_ = _args[18];
lean_object* v___y_1876_ = _args[19];
_start:
{
lean_object* v_res_1877_; 
v_res_1877_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg(v_upperBound_1857_, v___x_1858_, v_dsimpMethods_1859_, v_dsimpConfig_1860_, v_simpMethods_1861_, v_simpConfig_1862_, v_a_1863_, v_b_1864_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_, v___y_1875_);
lean_dec(v___y_1875_);
lean_dec_ref(v___y_1874_);
lean_dec(v___y_1873_);
lean_dec_ref(v___y_1872_);
lean_dec(v___y_1871_);
lean_dec_ref(v___y_1870_);
lean_dec(v___y_1869_);
lean_dec_ref(v___y_1868_);
lean_dec(v___y_1867_);
lean_dec(v___y_1866_);
lean_dec_ref(v___y_1865_);
lean_dec_ref(v___x_1858_);
lean_dec(v_upperBound_1857_);
return v_res_1877_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___lam__0(lean_object* v_dsimpMethods_1878_, lean_object* v_dsimpConfig_1879_, lean_object* v_simpMethods_1880_, lean_object* v_simpConfig_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_){
_start:
{
lean_object* v___x_1894_; lean_object* v_hypotheses_1895_; lean_object* v___x_1896_; lean_object* v_newHyps_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; 
v___x_1894_ = lean_st_ref_get(v___y_1883_);
v_hypotheses_1895_ = lean_ctor_get(v___x_1894_, 3);
lean_inc_ref(v_hypotheses_1895_);
lean_dec(v___x_1894_);
v___x_1896_ = lean_array_get_size(v_hypotheses_1895_);
v_newHyps_1897_ = lean_mk_empty_array_with_capacity(v___x_1896_);
v___x_1898_ = lean_unsigned_to_nat(0u);
v___x_1899_ = lean_box(0);
v___x_1900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1900_, 0, v___x_1899_);
lean_ctor_set(v___x_1900_, 1, v_newHyps_1897_);
v___x_1901_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg(v___x_1896_, v_hypotheses_1895_, v_dsimpMethods_1878_, v_dsimpConfig_1879_, v_simpMethods_1880_, v_simpConfig_1881_, v___x_1898_, v___x_1900_, v___y_1882_, v___y_1883_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_, v___y_1891_, v___y_1892_);
lean_dec_ref(v_hypotheses_1895_);
if (lean_ptr_tag(v___x_1901_) == 0)
{
lean_object* v_a_1902_; lean_object* v___x_1904_; uint8_t v_isShared_1905_; uint8_t v_isSharedCheck_1932_; 
v_a_1902_ = lean_ctor_get(v___x_1901_, 0);
v_isSharedCheck_1932_ = !lean_is_exclusive(v___x_1901_);
if (v_isSharedCheck_1932_ == 0)
{
v___x_1904_ = v___x_1901_;
v_isShared_1905_ = v_isSharedCheck_1932_;
goto v_resetjp_1903_;
}
else
{
lean_inc(v_a_1902_);
lean_dec(v___x_1901_);
v___x_1904_ = lean_box(0);
v_isShared_1905_ = v_isSharedCheck_1932_;
goto v_resetjp_1903_;
}
v_resetjp_1903_:
{
lean_object* v_fst_1906_; 
v_fst_1906_ = lean_ctor_get(v_a_1902_, 0);
if (!lean_is_scalar(v_fst_1906_))
{
lean_object* v_val_1928_; lean_object* v___x_1930_; 
lean_inc_ref(v_fst_1906_);
lean_dec(v_a_1902_);
v_val_1928_ = lean_ctor_get(v_fst_1906_, 0);
lean_inc(v_val_1928_);
lean_dec_ref_known(v_fst_1906_, 1);
if (v_isShared_1905_ == 0)
{
lean_ctor_set(v___x_1904_, 0, v_val_1928_);
v___x_1930_ = v___x_1904_;
goto v_reusejp_1929_;
}
else
{
lean_object* v_reuseFailAlloc_1931_; 
v_reuseFailAlloc_1931_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1931_, 0, v_val_1928_);
v___x_1930_ = v_reuseFailAlloc_1931_;
goto v_reusejp_1929_;
}
v_reusejp_1929_:
{
return v___x_1930_;
}
}
else
{
lean_object* v_snd_1907_; lean_object* v___x_1908_; lean_object* v_caches_1909_; lean_object* v_typeAnalysis_1910_; lean_object* v_target_1911_; uint8_t v_didChange_1912_; lean_object* v_eprBvProblem_1913_; lean_object* v___x_1915_; uint8_t v_isShared_1916_; uint8_t v_isSharedCheck_1926_; 
v_snd_1907_ = lean_ctor_get(v_a_1902_, 1);
lean_inc(v_snd_1907_);
lean_dec(v_a_1902_);
v___x_1908_ = lean_st_ref_take(v___y_1883_);
v_caches_1909_ = lean_ctor_get(v___x_1908_, 0);
v_typeAnalysis_1910_ = lean_ctor_get(v___x_1908_, 1);
v_target_1911_ = lean_ctor_get(v___x_1908_, 2);
v_didChange_1912_ = lean_ctor_get_uint8(v___x_1908_, sizeof(void*)*5);
v_eprBvProblem_1913_ = lean_ctor_get(v___x_1908_, 4);
v_isSharedCheck_1926_ = !lean_is_exclusive(v___x_1908_);
if (v_isSharedCheck_1926_ == 0)
{
lean_object* v_unused_1927_; 
v_unused_1927_ = lean_ctor_get(v___x_1908_, 3);
lean_dec(v_unused_1927_);
v___x_1915_ = v___x_1908_;
v_isShared_1916_ = v_isSharedCheck_1926_;
goto v_resetjp_1914_;
}
else
{
lean_inc(v_eprBvProblem_1913_);
lean_inc(v_target_1911_);
lean_inc(v_typeAnalysis_1910_);
lean_inc(v_caches_1909_);
lean_dec(v___x_1908_);
v___x_1915_ = lean_box(0);
v_isShared_1916_ = v_isSharedCheck_1926_;
goto v_resetjp_1914_;
}
v_resetjp_1914_:
{
lean_object* v___x_1918_; 
if (v_isShared_1916_ == 0)
{
lean_ctor_set(v___x_1915_, 3, v_snd_1907_);
v___x_1918_ = v___x_1915_;
goto v_reusejp_1917_;
}
else
{
lean_object* v_reuseFailAlloc_1925_; 
v_reuseFailAlloc_1925_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1925_, 0, v_caches_1909_);
lean_ctor_set(v_reuseFailAlloc_1925_, 1, v_typeAnalysis_1910_);
lean_ctor_set(v_reuseFailAlloc_1925_, 2, v_target_1911_);
lean_ctor_set(v_reuseFailAlloc_1925_, 3, v_snd_1907_);
lean_ctor_set(v_reuseFailAlloc_1925_, 4, v_eprBvProblem_1913_);
lean_ctor_set_uint8(v_reuseFailAlloc_1925_, sizeof(void*)*5, v_didChange_1912_);
v___x_1918_ = v_reuseFailAlloc_1925_;
goto v_reusejp_1917_;
}
v_reusejp_1917_:
{
lean_object* v___x_1919_; uint8_t v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1923_; 
v___x_1919_ = lean_st_ref_put(v___y_1883_, v___x_1918_);
v___x_1920_ = 0;
v___x_1921_ = lean_box(v___x_1920_);
if (v_isShared_1905_ == 0)
{
lean_ctor_set(v___x_1904_, 0, v___x_1921_);
v___x_1923_ = v___x_1904_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v___x_1921_);
v___x_1923_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
return v___x_1923_;
}
}
}
}
}
}
else
{
lean_object* v_a_1933_; lean_object* v___x_1935_; uint8_t v_isShared_1936_; uint8_t v_isSharedCheck_1940_; 
v_a_1933_ = lean_ctor_get(v___x_1901_, 0);
v_isSharedCheck_1940_ = !lean_is_exclusive(v___x_1901_);
if (v_isSharedCheck_1940_ == 0)
{
v___x_1935_ = v___x_1901_;
v_isShared_1936_ = v_isSharedCheck_1940_;
goto v_resetjp_1934_;
}
else
{
lean_inc(v_a_1933_);
lean_dec(v___x_1901_);
v___x_1935_ = lean_box(0);
v_isShared_1936_ = v_isSharedCheck_1940_;
goto v_resetjp_1934_;
}
v_resetjp_1934_:
{
lean_object* v___x_1938_; 
if (v_isShared_1936_ == 0)
{
v___x_1938_ = v___x_1935_;
goto v_reusejp_1937_;
}
else
{
lean_object* v_reuseFailAlloc_1939_; 
v_reuseFailAlloc_1939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1939_, 0, v_a_1933_);
v___x_1938_ = v_reuseFailAlloc_1939_;
goto v_reusejp_1937_;
}
v_reusejp_1937_:
{
return v___x_1938_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___lam__0___boxed(lean_object* v_dsimpMethods_1941_, lean_object* v_dsimpConfig_1942_, lean_object* v_simpMethods_1943_, lean_object* v_simpConfig_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_){
_start:
{
lean_object* v_res_1957_; 
v_res_1957_ = l_Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass___lam__0(v_dsimpMethods_1941_, v_dsimpConfig_1942_, v_simpMethods_1943_, v_simpConfig_1944_, v___y_1945_, v___y_1946_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_);
lean_dec(v___y_1955_);
lean_dec_ref(v___y_1954_);
lean_dec(v___y_1953_);
lean_dec_ref(v___y_1952_);
lean_dec(v___y_1951_);
lean_dec_ref(v___y_1950_);
lean_dec(v___y_1949_);
lean_dec_ref(v___y_1948_);
lean_dec(v___y_1947_);
lean_dec(v___y_1946_);
lean_dec_ref(v___y_1945_);
return v_res_1957_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0(lean_object* v_upperBound_1968_, lean_object* v___x_1969_, lean_object* v_dsimpMethods_1970_, lean_object* v_dsimpConfig_1971_, lean_object* v_simpMethods_1972_, lean_object* v_simpConfig_1973_, lean_object* v_inst_1974_, lean_object* v_R_1975_, lean_object* v_a_1976_, lean_object* v_b_1977_, lean_object* v_c_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_){
_start:
{
lean_object* v___x_1991_; 
v___x_1991_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___redArg(v_upperBound_1968_, v___x_1969_, v_dsimpMethods_1970_, v_dsimpConfig_1971_, v_simpMethods_1972_, v_simpConfig_1973_, v_a_1976_, v_b_1977_, v___y_1979_, v___y_1980_, v___y_1981_, v___y_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_, v___y_1988_, v___y_1989_);
return v___x_1991_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0___boxed(lean_object** _args){
lean_object* v_upperBound_1992_ = _args[0];
lean_object* v___x_1993_ = _args[1];
lean_object* v_dsimpMethods_1994_ = _args[2];
lean_object* v_dsimpConfig_1995_ = _args[3];
lean_object* v_simpMethods_1996_ = _args[4];
lean_object* v_simpConfig_1997_ = _args[5];
lean_object* v_inst_1998_ = _args[6];
lean_object* v_R_1999_ = _args[7];
lean_object* v_a_2000_ = _args[8];
lean_object* v_b_2001_ = _args[9];
lean_object* v_c_2002_ = _args[10];
lean_object* v___y_2003_ = _args[11];
lean_object* v___y_2004_ = _args[12];
lean_object* v___y_2005_ = _args[13];
lean_object* v___y_2006_ = _args[14];
lean_object* v___y_2007_ = _args[15];
lean_object* v___y_2008_ = _args[16];
lean_object* v___y_2009_ = _args[17];
lean_object* v___y_2010_ = _args[18];
lean_object* v___y_2011_ = _args[19];
lean_object* v___y_2012_ = _args[20];
lean_object* v___y_2013_ = _args[21];
lean_object* v___y_2014_ = _args[22];
_start:
{
lean_object* v_res_2015_; 
v_res_2015_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_Normalize_rewriteRulesPass_spec__0(v_upperBound_1992_, v___x_1993_, v_dsimpMethods_1994_, v_dsimpConfig_1995_, v_simpMethods_1996_, v_simpConfig_1997_, v_inst_1998_, v_R_1999_, v_a_2000_, v_b_2001_, v_c_2002_, v___y_2003_, v___y_2004_, v___y_2005_, v___y_2006_, v___y_2007_, v___y_2008_, v___y_2009_, v___y_2010_, v___y_2011_, v___y_2012_, v___y_2013_);
lean_dec(v___y_2013_);
lean_dec_ref(v___y_2012_);
lean_dec(v___y_2011_);
lean_dec_ref(v___y_2010_);
lean_dec(v___y_2009_);
lean_dec_ref(v___y_2008_);
lean_dec(v___y_2007_);
lean_dec_ref(v___y_2006_);
lean_dec(v___y_2005_);
lean_dec(v___y_2004_);
lean_dec_ref(v___y_2003_);
lean_dec_ref(v___x_1993_);
lean_dec(v_upperBound_1992_);
return v_res_2015_;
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
